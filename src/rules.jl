# REWRITING.md — rule objects, RuleSet/RuleIndex, RuleWorkspace, and the
# native rewrite pass. `RuleSet` is the immutable compiled artifact;
# `RuleWorkspace` is the mutable application context and the rewriter
# callable (`x -> expr′ | nothing`).

###
### Rule objects (§2)
###

"""
    RhsT

`FunctionWrapper` signature for callable rule RHSs:
`(view::SubstitutionView) -> Union{expr, nothing}` — `nothing` means
"matched but produce nothing": the caller falls through to the next rule.
"""
const RhsT = FunctionWrapper{
    Union{BasicSymbolic{SymReal}, Nothing}, Tuple{SubstitutionView},
}

"""
    RhsPlan

An rhs template compiled against the lhs var ids — evaluation reads
`eng.binds` by index and splices segment captures positionally, never
building a `Sym → value` dict.

# Extended help

`vid_of[i]` is the pattern var id bound at template-IR node `i` (`0` =
not a marker); a negative value `-k` is a `param` splice resolved from
`param_names[k]` at eval. `updates` caches exactly the node indices
needing rebuild on eval — everything else keeps `ir[i]`.

`RhsPlan(ir, root, vid_of, updates)` builds a param-free plan
(`param_names = Symbol[]`).
"""
struct RhsPlan
    "Template DAG."
    ir::IRStructure{SymReal}
    "Node index of the template root."
    root::Int32
    "template node -> pattern var id (`0` = not a marker node); `-k`
    splices `param_names[k]`'s runtime value."
    vid_of::Vector{Int32}
    "template-IR indices whose subtree contains a marker, sorted —
    the only nodes `_rhs_eval` rebuilds."
    updates::Vector{Int32}
    "param names indexed by `-vid_of` — the `Dict` key, not the sym."
    param_names::Vector{Symbol}
end

"`RhsPlan(ir, root, vid_of, updates)` — a param-free template plan."
RhsPlan(ir, root, vid_of, updates) =
    RhsPlan(ir, root, vid_of, updates, Symbol[])

"""
    $TYPEDSIGNATURES

Compile the rhs template `rhs` against `pat`'s var table. Every marker
term in `rhs` must be a pattern variable — unknown vars throw
`ArgumentError`.
"""
function _compile_rhs(rhs::BasicSymbolic{SymReal}, pat::Matcher)
    ir = IRStructure{SymReal}()
    root = populate_ir!(ir, rhs)
    n = length(ir)
    vid_of = zeros(Int32, n)
    needs = falses(n)
    updates = Int32[]
    param_of = Dict{Symbol, Int32}()
    param_names = Symbol[]
    g = ir.dependency_graph
    for i in 1:n
        t = ir[i]
        if is_marker_term(t)
            sym = varsym(t)
            vid = get(pat.var_of, sym, zero(Int32))
            vid == 0 && throw(
                ArgumentError(lazy"rhs variable $sym is not a pattern variable")
            )
            vid_of[i] = vid
        elseif is_param_term(t)
            name = nameof(_marker_inner(t))
            vid_of[i] = -get!(
                () -> (push!(param_names, name); Int32(length(param_names))),
                param_of, name
            )
        end
        # `symbols` is postorder — a node needs work iff it's a marker or
        # any already-visited dependency does.
        needs[i] = vid_of[i] != 0 ||
            any(j -> needs[j], Graphs.outneighbors(g, i))
        needs[i] && push!(updates, Int32(i))
    end
    return RhsPlan(ir, root, vid_of, updates, param_names)
end

"""
    CompiledRule

A compiled lhs ([`Matcher`](@ref)) plus its `Constraint`s and rhs —
either an [`RhsPlan`](@ref) template or an [`RhsT`](@ref) callable.
Built by [`mmrule`](@ref) — called implicitly by `convert`, so a
`CompiledRule[lhs => rhs, ...]` literal or a `push!`/`setindex!` into
a `Vector{CompiledRule}` compiles bare pairs. Keyword arguments
(`vars`, `constraints`) require an explicit `mmrule` call.
"""
struct CompiledRule
    pat::Matcher
    constraints::Vector{Constraint}
    rhs::Union{RhsPlan, RhsT}
end

"""
    mmrule(lhs => rhs; vars = Dict(), constraints = Constraint[])

Build a [`CompiledRule`](@ref). `lhs` is compiled via
[`compile_pattern`](@ref); `rhs` is a symbolic template (compiled to an
[`RhsPlan`](@ref)), a callable `f(view) -> expr | nothing`, or any
other value, which is wrapped as a literal `Const`.
`vars` maps pattern variables to [`VarSpec`](@ref)s; `constraints` are
cross-variable checks — see [`Constraint`](@ref).

Called implicitly when a `lhs => rhs` pair is `convert`ed to
[`CompiledRule`](@ref) — e.g. in a `CompiledRule[pairs...]` literal —
so `mmrule` is only needed when passing `vars` or `constraints`.
"""
function mmrule(
        lhs::Pair{BasicSymbolic{SymReal}, T};
        vars::AbstractDict{BasicSymbolic{SymReal}, VarSpecT} =
            Dict{BasicSymbolic{SymReal}, VarSpecT}(),
        constraints = Constraint[],
    ) where {T}
    (l, rhs) = lhs
    pat = compile_pattern(l; vars)
    return CompiledRule(pat, Constraint[constraints...], _make_rhs(rhs, pat))
end

# Lets `CompiledRule[lhs => rhs, ...]` literals and `push!`/`setindex!`
# into `Vector{CompiledRule}` compile pairs through `mmrule`. Pairs
# needing `vars`/`constraints` still require an explicit `mmrule` call.
Base.convert(::Type{CompiledRule}, x::Pair{BasicSymbolic{SymReal}}) = mmrule(x)

# An `mmrule`-style rhs against `pat`'s var table.
_make_rhs(rhs::BasicSymbolic{SymReal}, pat::Matcher) = _compile_rhs(rhs, pat)
_make_rhs(rhs, pat::Matcher) =
    hasmethod(rhs, Tuple{SubstitutionView}) ? RhsT(rhs) :
    _compile_rhs(Const{SymReal}(rhs), pat)

"""
    $TYPEDSIGNATURES

`CompiledRule` is immutable — `copy` is free.
"""
Base.copy(rule::CompiledRule) = rule

# The rule application: template evals by var id, callable gets the view.
function _apply_rhs(rule::CompiledRule, eng::MatchEngine)
    rhs = rule.rhs
    rhs isa RhsPlan && return _rhs_eval(rhs, eng)
    return rhs(SubstitutionView(eng, eng.steps))
end

# Evaluate a compiled template against the live engine — `instantiate`'s
# postorder walk with `binds`-indexed marker resolution instead of a dict.
# Only `updates` nodes are rebuilt; subtrees with no markers keep `ir[i]`.
function _rhs_eval(plan::RhsPlan, eng::MatchEngine)
    ir = plan.ir
    g = ir.dependency_graph
    out = copy(ir.symbols)
    vid_of = plan.vid_of
    specs = eng.pat.var_specs
    for i in plan.updates
        vid = vid_of[i]
        if vid > 0
            # segment markers keep the `ir[i]` placeholder — the parent's
            # arg loop splices `b.seq[vid]` directly and only materializes
            # on a head mismatch; a bare root is handled at the return.
            MData.isa_variant(specs[vid], VarSpec.Segment) ||
                (out[i] = _bound_value(eng, vid))
            continue
        elseif vid < 0
            # param splice — resolve against the live params table
            out[i] = _param_value(eng, plan.param_names[-vid])
            continue
        end
        t = ir[i]
        nbs = Graphs.outneighbors(g, i)
        op = operation(t)
        argstart = op isa BasicSymbolic{SymReal} ? 2 : 1
        # `out[nbs[1]]` is the (possibly rebuilt) head — a param nested
        # inside a computed op splices there even though the head node's
        # own vid is 0; heads bound via extras materialize as Const(op).
        newop = argstart == 2 ? unwrap_const(out[nbs[1]]) : op
        # +/* get free splicing + identity-Const elision from
        # add_worker/mul_worker; other heads need it explicit (g(g(x))
        # is not g(x)).
        canon = newop === (+) || newop === (*)
        id = canon ? nothing : _identity_el(newop, symtype(t))
        newargs = ArgsT{SymReal}()
        sizehint!(newargs, length(nbs) - argstart + 1)
        for j in argstart:length(nbs)
            c_vid = vid_of[nbs[j]]
            if c_vid > 0 &&
                    MData.isa_variant(specs[c_vid], VarSpec.Segment)
                if eng.binds.seg_op[c_vid] === newop
                    # same head — splice the captured arg list; the term
                    # is never materialized
                    append!(newargs, eng.binds.seq[c_vid])
                    continue
                end
                cexpr = _bound_value(eng, c_vid)
                if !canon && isconst(cexpr) && id !== nothing &&
                        isequal(unwrap_const(cexpr), id)::Bool
                    # Const identity capture under this head: zero args
                    # (§5.6); any other Const is a one-element literal.
                    continue
                end
                push!(newargs, cexpr)
            else
                push!(newargs, out[nbs[j]])
            end
        end
        if newop === (+)
            out[i] = SymbolicUtils.add_worker(SymReal, newargs)
        elseif newop === (*)
            out[i] = SymbolicUtils.mul_worker(SymReal, newargs)
        else
            out[i] = maketerm(typeof(t), newop, newargs, metadata(t))
        end
    end
    r = plan.root
    rv = vid_of[r]
    if rv > 0 && MData.isa_variant(specs[rv], VarSpec.Segment)
        return _bound_value(eng, rv)
    end
    return out[r]
end

###
### RuleIndex (§5)
###

"""
    RuleIndex

Abstract dispatch seam for many-to-one lookup:
`lookup!(idx, buf, ws, x, sroot)` appends candidate rule ids to `buf`.
Phase 1 is [`BucketIndex`](@ref); [`DiscrimNet`](@ref) is Phase 2.
"""
abstract type RuleIndex end

const _NO_RULES = SmallV{Int32}()

"""
    BucketIndex <: RuleIndex

Phase-1 index: rules bucketed by root-obligation signature — a fixed
`op` head, a slot/marked head (`any_head`), or a leaf literal
(`leaf_rules`).

# Extended help

`arity[i]` is rule `i`'s `(min, max)` subject-arity bounds (`optional`
counts 0-or-1). `coerce` holds the ids of rules whose root is an
associative head with an identity element: they additionally match any
subject that is *not* a call of that op through singleton identity
coercion (DESIGN.md §4.6), viable when the bounds include exactly one
argument (`lo <= 1 <= hi`). `flatten` holds the ids of rules whose root
is a static associative head (a symbolic head carrying
`OperationTraitsCtx`, or a function with an `is_associative` method):
the engine flattens nested same-op subject args before matching
(DESIGN.md §4.5), so the flattened arity can exceed the syntactic one
and same-op subjects are nominated regardless of the lower bound.
"""
struct BucketIndex <: RuleIndex
    "root op identity -> rule ids."
    by_op::Dict{Any, SmallV{Int32}}
    "rules whose root matches any head (slot roots, slot-headed calls)."
    any_head::SmallV{Int32}
    "rules whose root is ground/literal."
    leaf_rules::SmallV{Int32}
    "rule id -> (min, max) subject-arg bounds at the root."
    arity::Vector{Tuple{Int, Int}}
    "(op, rule id) pairs identity-coercion-eligible at the root (§4.6)."
    coerce::Vector{Tuple{Any, Int32}}
    "(op, rule id) pairs whose root flattens under an associative head
    (§4.5) — same-op subjects skip the arity lower bound."
    flatten::Vector{Tuple{Any, Int32}}
end

# Saturating upper-bound add — unbounded segment maxes are `typemax(Int)`,
# so `hi + h` overflows; both operands are non-negative so a negative sum
# means saturate.
@inline _sat_add(hi::Int, h::Int) = hi + h < 0 ? typemax(Int) : hi + h

# (min, max) subject args a root plan can consume. Bare slot/segment/literal
# roots are arity-agnostic — bucketing, not this bound, selects them.
function _root_arity(pat::Matcher, plan::NodePlanT)
    return @match plan begin
        NodePlan.Call(; children) => (length(children), length(children))
        NodePlan.SeqCall(; children) => begin
            lo = hi = 0
            for c in children
                (l, h) = _child_take(pat, pat.plans[c])
                lo += l
                hi = _sat_add(hi, h)
            end
            (lo, hi)
        end
        NodePlan.CommCall(; fixed, slots, optionals, segments) =>
            _ac_arity(pat, fixed, slots, optionals, segments)
        NodePlan.ACCall(; fixed, slots, optionals, segments) =>
            _ac_arity(pat, fixed, slots, optionals, segments)
        _ => (0, typemax(Int))
    end
end

# CommCall/ACCall arity: fixed children and slots consume exactly one
# arg each, optionals 0-or-1, segments their spec range.
function _ac_arity(pat::Matcher, fixed, slots, optionals, segments)
    lo = length(fixed) + length(slots)
    hi = lo + length(optionals)
    for s in segments
        (l, h) = _child_take(pat, pat.plans[s])
        lo += l
        hi = _sat_add(hi, h)
    end
    return (lo, hi)
end

# Subject args one pattern child consumes: slots 1 (0..1 when optional),
# segments their spec range, anything else exactly 1.
function _child_take(pat::Matcher, plan::NodePlanT)
    return @match plan begin
        NodePlan.Slot(; optional) => (optional ? 0 : 1, 1)
        NodePlan.Segment(; var_id) => begin
            @match pat.var_specs[var_id] begin
                VarSpec.Segment(; min, max) => (min, max)
                _ => (0, typemax(Int))
            end
        end
        _ => (1, 1)
    end
end

# Root op + head marker for call-ish plans.
_root_op_head(plan::NodePlanT) = @match plan begin
    NodePlan.Call(; op, head) => (op, head)
    NodePlan.SeqCall(; op, head) => (op, head)
    NodePlan.CommCall(; op, head) => (op, head)
    NodePlan.ACCall(; op, head) => (op, head)
    NodePlan.ParamCall(; op, head) => (op, head)
    _ => (nothing, zero(Int32))
end

function _build_index(rules::Vector{CompiledRule})
    n = length(rules)
    idx = BucketIndex(
        Dict{Any, SmallV{Int32}}(), SmallV{Int32}(), SmallV{Int32}(),
        Vector{Tuple{Int, Int}}(undef, n), Tuple{Any, Int32}[],
        Tuple{Any, Int32}[]
    )
    for id in Int32(1):Int32(n)
        pat = rules[id].pat
        plan = pat.plans[pat.root]
        idx.arity[id] = _root_arity(pat, plan)
        if MData.isa_variant(plan, NodePlan.Literal)
            push!(idx.leaf_rules, id)
            continue
        end
        if MData.isa_variant(plan, NodePlan.Slot) ||
                MData.isa_variant(plan, NodePlan.Segment) ||
                MData.isa_variant(plan, NodePlan.Param)
            # bare var or runtime literal — matches any node
            push!(idx.any_head, id)
            continue
        end
        (op, head) = _root_op_head(plan)
        if head != 0 && (is_marker_term(op) || is_param_term(op))
            # slot-headed call — matches any op
            push!(idx.any_head, id)
        else
            push!(get!(() -> SmallV{Int32}(), idx.by_op, op), id)
            # identity coercion (§4.6) and flattening (§4.5) apply to
            # fixed-head Seq/AC roots — Comm heads are never
            # associative, and segment-driven SeqCall plans of
            # non-associative heads fail the associativity check here
            if (
                    MData.isa_variant(plan, NodePlan.SeqCall) ||
                        MData.isa_variant(plan, NodePlan.ACCall)
                ) && _is_associative_head(op, symtype(pat.ir[pat.root]))
                push!(idx.flatten, (op, id))
                _identity_el(op, symtype(pat.ir[pat.root])) !== nothing &&
                    push!(idx.coerce, (op, id))
            end
        end
    end
    return idx
end

###
### DiscrimNet (§5, Phase 2)
###

# (op, arity) key for deterministic call-head edges. `isequal`/`hash`
# make it a `Dict` key; ops are interned so `===` suffices.
struct NetOp
    op::Any
    arity::Int
end

Base.isequal(a::NetOp, b::NetOp) = a.op === b.op && a.arity == b.arity
Base.hash(k::NetOp, h::UInt) = hash(k.arity, hash(k.op, h)::UInt)

# One deferred-subtree edge: `SeqCall`/`CommCall`/`ACCall` confirm
# `iscall` + `op` (`nothing` = head-marker, any op) + `lo <= arity <=
# hi`, then the engine does the real match under that head. `coerce` is
# set when the head is associative with an identity element: the edge
# also fires on subject nodes that are *not* calls of `op` (leaves and
# other heads), where the engine treats the subject as the singleton
# argument list `[subject]` (DESIGN.md §4.6) — viable when the pattern
# can consume exactly one argument (`lo <= 1 <= hi`). `flatten` is set
# when the head is statically associative: the engine flattens nested
# same-op subject args (DESIGN.md §4.5), so the arity lower bound is
# undecidable syntactically and only `arity <= hi` gates the edge.
struct NetDefer
    op::Any
    lo::Int
    hi::Int
    next::Int32
    coerce::Bool
    flatten::Bool
end

"""
    NetState

One trie node of a [`DiscrimNet`](@ref) — the continuation frontier
shared by all patterns whose preorder label prefixes reach it.

# Extended help

- `ops`: `(op, arity)` → next — deterministic call-head transition.
- `opwilds`: `arity` → next — head-marker call (`slot(f)(…)`) — any op.
- `literals`: literal leaf expr → next.
- `defers`: `SeqCall`/`CommCall`/`ACCall` subtree edges — confirm
  `iscall` + `op` (`nothing` = head-marker, any op) + arity bounds,
  then hand the whole subtree to the engine.
- `wild`: slot transition — fires on any subject node (`0` = none).
- `finals`: rule ids whose label sequence ends here.
"""
mutable struct NetState
    ops::Dict{NetOp, Int32}
    opwilds::Dict{Int, Int32}
    literals::Dict{BasicSymbolic{SymReal}, Int32}
    defers::Vector{NetDefer}
    wild::Int32
    finals::SmallV{Int32}
end

NetState() = NetState(
    Dict{NetOp, Int32}(), Dict{Int, Int32}(),
    Dict{BasicSymbolic{SymReal}, Int32}(),
    NetDefer[], Int32(0), SmallV{Int32}()
)

"""
    DiscrimNet <: RuleIndex

Phase-2 index: a shared trie over every pattern's preorder obligation
sequence — select with `RuleSet(rules, DiscrimNet)`. Faster than
[`BucketIndex`](@ref) wherever many rules share a root head but differ
in literals or deeper structure; never slower by design
(over-approximates survivors — the engine still decides).

# Extended help

`Call` children descend positionally; slot obligations are wildcard
edges (predicates, `want_type`s and non-linearity stay with the
engine); `SeqCall`/`CommCall`/`ACCall` subtrees only confirm op + arity
bounds and defer to the engine. Evaluation is NFA simulation over
`ws.subj`, memoized per `(state, subj_node)` in `ws.net_cache`:
subject-IR interning makes a DAG-shared subterm evaluate once, and
fixpoint iterations re-evaluate only newly created nodes.
"""
struct DiscrimNet <: RuleIndex
    states::Vector{NetState}
end

DiscrimNet() = DiscrimNet(NetState[NetState()])

# Allocate a state and return its id.
function _net_new!(net::DiscrimNet)
    push!(net.states, NetState())
    return Int32(length(net.states))
end

# Edge `key` out of `d` (a per-state transition map), creating the
# target on demand.
function _net_next!(net::DiscrimNet, d::Dict{K, Int32}, key::K) where {K}
    return get!(() -> _net_new!(net), d, key)
end

# Insert pattern node `i`'s obligations starting at state `σ`; returns
# the state where the node's continuation begins (for `Call`, after all
# children are consumed).
function _net_insert!(net::DiscrimNet, pat::Matcher, i::Int32, σ::Int32)
    plan = pat.plans[i]
    return @match plan begin
        NodePlan.Literal() =>
            _net_next!(net, net.states[σ].literals, pat.ir[i])
        NodePlan.Slot() => begin
            st = net.states[σ]
            st.wild == 0 && (st.wild = _net_new!(net))
            st.wild
        end
        NodePlan.Param() => begin
            # runtime literal — the net can't know the value, so wild
            st = net.states[σ]
            st.wild == 0 && (st.wild = _net_new!(net))
            st.wild
        end
        NodePlan.Call(; op, head, children) => begin
            σ = head != 0 && is_marker_term(op) ?
                _net_next!(net, net.states[σ].opwilds, length(children)) :
                _net_next!(
                    net, net.states[σ].ops,
                    NetOp(op, length(children))
                )
            for c in children
                σ = _net_insert!(net, pat, c, σ)
            end
            σ
        end
        NodePlan.SeqCall(; op, head) =>
            _net_defer!(net, σ, pat, plan, op, head, symtype(pat.ir[i]))
        NodePlan.CommCall(; op, head) =>
            _net_defer!(net, σ, pat, plan, op, head)
        NodePlan.ACCall(; op, head) =>
            _net_defer!(net, σ, pat, plan, op, head, symtype(pat.ir[i]))
        NodePlan.ParamCall() => begin
            # the resolved op's traits (and identity coercion /
            # flattening) are runtime decisions — the net can't
            # filter, so consume one subject node and defer to the
            # engine, like a slot
            st = net.states[σ]
            st.wild == 0 && (st.wild = _net_new!(net))
            st.wild
        end
        NodePlan.Segment() =>
            error("unreachable: segment obligation reached the discrim net")
    end
end

# Defer edge: deterministic confirm = `iscall` + op (head-marker →
# `nothing` = any op) + subject-arity bounds from `_root_arity`.
# Identical edges out of `σ` share the target. `ST` is the pattern
# node's symtype (`nothing` for `CommCall`, whose heads are never
# associative): a statically associative head marks the edge `flatten`
# (nested same-op subject args expand — §4.5 — so the arity lower bound
# is undecidable syntactically) and, with an identity element, `coerce`
# — subject nodes that are not calls of `op` can still match through
# identity coercion.
function _net_defer!(
        net::DiscrimNet, σ::Int32, pat::Matcher,
        plan::NodePlanT, @nospecialize(op), head::Int32, ST = nothing
    )
    (lo, hi) = _root_arity(pat, plan)
    o = op isa BasicSymbolic{SymReal} && is_marker_term(op) ? nothing : op
    flatten = ST !== nothing && _is_associative_head(op, ST)
    coerce = flatten && _identity_el(op, ST) !== nothing
    ds = net.states[σ].defers
    for d in ds
        d.op === o && d.lo == lo && d.hi == hi && d.coerce == coerce &&
            d.flatten == flatten && return d.next
    end
    σ2 = _net_new!(net)
    push!(ds, NetDefer(o, lo, hi, σ2, coerce, flatten))
    return σ2
end

function _build_net(rules::Vector{CompiledRule})
    net = DiscrimNet()
    for rid in Int32(1):Int32(length(rules))
        pat = rules[rid].pat
        σ = _net_insert!(net, pat, pat.root, Int32(1))
        push!(net.states[σ].finals, rid)
    end
    return net
end

"""
    RuleSet{I <: RuleIndex}

The compiled artifact: the rules plus the dispatch index,
built once by `RuleSet(rules, index)` and shareable across tasks and
calls — all mutable state lives in [`RuleWorkspace`](@ref). The one
sanctioned mutation is [`set_rhs!`](@ref).
"""
struct RuleSet{I <: RuleIndex}
    "Rules in declaration order — application order."
    rules::Vector{CompiledRule}
    "Candidate index — `BucketIndex` today, `DiscrimNet` later."
    index::I
end

"""
    RuleSet(rules::AbstractVector{CompiledRule}, index = BucketIndex)

Bundle a collection of [`CompiledRule`](@ref)s into a
`RuleSet` — `CompiledRule[lhs => rhs, ...]` literals compile each
pair via [`mmrule`](@ref). Builds the dispatch index once,
shareable globally. `index` selects the [`RuleIndex`](@ref):
[`BucketIndex`](@ref) (default) or [`DiscrimNet`](@ref).

SymbolicUtils.jl exports a different `RuleSet`; qualifying
`MatchMaker.RuleSet` (or `using MatchMaker: RuleSet`) disambiguates.
"""
function RuleSet(
        rules::AbstractVector{CompiledRule},
        ::Type{index} = BucketIndex,
    ) where {index <: RuleIndex}
    rs = collect(CompiledRule, rules)
    return RuleSet{index}(rs, _make_index(index, rs))
end

_make_index(::Type{BucketIndex}, rs) = _build_index(rs)
_make_index(::Type{DiscrimNet}, rs) = _build_net(rs)

"""
    $TYPEDSIGNATURES

Replace rule `i`'s rhs in place — `rhs` is whatever [`mmrule`](@ref)
accepts, recompiled against the existing `pat`. Pattern and
constraints are untouched, so the index and every [`RuleWorkspace`](@ref)
on `rs` stay valid. Mutate between passes, not concurrently.
"""
function set_rhs!(rs::RuleSet, i::Integer, rhs)
    rule = rs.rules[i]
    rs.rules[i] =
        CompiledRule(rule.pat, rule.constraints, _make_rhs(rhs, rule.pat))
    return rs
end

"""
    $TYPEDSIGNATURES

Shallow copy: a fresh `rules` vector sharing the index.
"""
Base.copy(rs::RuleSet{I}) where {I <: RuleIndex} =
    RuleSet{I}(copy(rs.rules), rs.index)

###
### RuleWorkspace (§4)
###

"""
    RuleWorkspace

The mutable application context — and the rewriter callable. Holds one
shared subject `IRStructure`, a lazily created [`MatchEngine`](@ref)
per rule (`reset!` between sites, not re-allocated), the candidate
buffer, and the `net_cache`. Build one per [`RuleSet`](@ref) and reuse.

```julia
(ws::RuleWorkspace)(x) -> expr′ | nothing   # first-match rule application
```

`ws.maxsteps` is a mutable per-site budget. `ws.params` holds the values
[`param`](@ref) literals match against — replace it between passes with
[`set_params!`](@ref).
"""
mutable struct RuleWorkspace
    "The ruleset this workspace serves."
    set::RuleSet
    "Per-site search budget, mutable between passes."
    maxsteps::Int
    "Shared subject DAG — populated once per site, shared by all engines."
    subj::IRStructure{SymReal}
    "Per-rule engines, lazily created then `reset!` per site."
    engines::Vector{Union{Nothing, MatchEngine}}
    "Candidate buffer for `lookup!`."
    candbuf::SmallV{Int32}
    "Phase-2 memo: (state, subj_node) -> next-state set (§7 —
    persists across iterations; unused under `BucketIndex`)."
    net_cache::Dict{Tuple{Int32, Int32}, SmallV{Int32}}
    "Runtime values for `param` literals — swap via [`set_params!`](@ref)."
    params::Union{Nothing, ParamDict}
end

function RuleWorkspace(
        rs::RuleSet;
        maxsteps::Int = typemax(Int), params::Union{AbstractDict{Symbol}, Nothing} = nothing
    )
    return RuleWorkspace(
        rs, maxsteps, IRStructure{SymReal}(),
        Union{Nothing, MatchEngine}[nothing for _ in rs.rules],
        SmallV{Int32}(), Dict{Tuple{Int32, Int32}, SmallV{Int32}}(),
        params === nothing ? nothing : _as_paramdict(params)
    )
end

"""
    $TYPEDSIGNATURES

`set_rhs!(ws.set, i, rhs)` — nothing in a workspace caches the rhs.
"""
set_rhs!(ws::RuleWorkspace, i::Integer, rhs) =
    (set_rhs!(ws.set, i, rhs); ws)

"""
    $TYPEDSIGNATURES

Replace `ws`'s `param` value table — engines observe it from the next
site, so swap between passes. A `Dict{Symbol, BasicSymbolic{SymReal}}`
is stored live (mutations are observed); other dictionaries are
converted. Mutating the table while a search is suspended is undefined
behavior (see [`param`](@ref)). Returns `ws`.
"""
function set_params!(ws::RuleWorkspace, params::AbstractDict{Symbol})
    ws.params = _as_paramdict(params)
    return ws
end

# Append candidate rule ids for subject `x` (`sroot` is its node in
# `ws.subj`): root-head bucket ∪ spills, arity-filtered. `buf` is
# caller-owned scratch.
function lookup!(
        idx::BucketIndex, buf::SmallV{Int32}, ws::RuleWorkspace,
        x::BasicSymbolic{SymReal}, sroot::Int32
    )
    empty!(buf)
    n = iscall(x) ? length(arguments(x)) : 0
    sop = iscall(x) ? operation(x) : nothing
    if iscall(x)
        ids = get(idx.by_op, sop, _NO_RULES)
        for id in ids
            (lo, hi) = idx.arity[id]
            lo <= n <= hi && push!(buf, id)
        end
        # flattening (§4.5): nested same-op args expand under an
        # associative head, so the arity lower bound is undecidable
        # syntactically — nominate same-op subjects unconditionally.
        # The upper bound is still sound: it never shrinks the arity.
        for (fop, id) in idx.flatten
            fop === sop && n <= idx.arity[id][2] && push!(buf, id)
        end
    else
        append!(buf, idx.leaf_rules)
    end
    for id in idx.any_head
        (lo, hi) = idx.arity[id]
        lo <= n <= hi && push!(buf, id)
    end
    # identity coercion (§4.6): a subject that is not a call of the
    # rule's op matches as the singleton argument list `[subject]`
    for (cop, id) in idx.coerce
        cop === sop && continue
        (lo, hi) = idx.arity[id]
        lo <= 1 <= hi && push!(buf, id)
    end
    # buckets append by kind — restore declaration order for apply
    sort!(buf)
    return buf
end

###
### Net evaluation — go(σ, s) = NFA states after consuming subject node s
###

# Fold `s`'s call children through `go` starting from `σ`: the Op/
# OpWild head transition consumed `s`; each child subtree advances the
# frontier one label.
function _net_descend!(
        out::SmallV{Int32}, net::DiscrimNet, ws::RuleWorkspace,
        σ::Int32, nbs, argstart::Int
    )
    states = SmallV{Int32}()
    push!(states, σ)
    for j in argstart:length(nbs)
        isempty(states) && break
        next = SmallV{Int32}()
        for σc in states
            for σn in _net_go(net, ws, σc, nbs[j])
                σn in next || push!(next, σn)
            end
        end
        states = next
    end
    for σn in states
        σn in out || push!(out, σn)
    end
    return out
end

function _net_go(
        net::DiscrimNet, ws::RuleWorkspace, σ::Int32, s::Int32
    )
    key = (σ, s)
    cached = get(ws.net_cache, key, nothing)
    cached !== nothing && return cached
    subj = ws.subj
    t = subj[s]
    st = net.states[σ]
    out = SmallV{Int32}()
    if iscall(t)
        nbs = Graphs.outneighbors(subj.dependency_graph, s)
        op = operation(t)
        argstart = op isa BasicSymbolic{SymReal} ? 2 : 1
        arity = length(nbs) - argstart + 1
        # the subject fixes the exact keys — direct gets, not edge scans
        σ2 = get(st.ops, NetOp(op, arity), Int32(0))
        σ2 != 0 && _net_descend!(out, net, ws, σ2, nbs, argstart)
        σ2 = get(st.opwilds, arity, Int32(0))
        σ2 != 0 && _net_descend!(out, net, ws, σ2, nbs, argstart)
        for d in st.defers
            if (d.op === nothing || d.op === op)
                # `flatten` heads expand nested same-op args (§4.5), so
                # the arity lower bound is undecidable syntactically
                (d.flatten || d.lo <= arity) &&
                    arity <= d.hi && push!(out, d.next)
            elseif d.coerce && d.lo <= 1 <= d.hi
                # a non-`op` call still matches an associative-with-
                # identity head by singleton coercion (§4.6)
                push!(out, d.next)
            end
        end
    else
        σ2 = get(st.literals, t, Int32(0))
        σ2 != 0 && push!(out, σ2)
        for d in st.defers
            # identity coercion (§4.6): the leaf becomes the singleton
            # argument list `[leaf]` under an associative head with an
            # identity element
            d.coerce && d.lo <= 1 <= d.hi && push!(out, d.next)
        end
    end
    st.wild != 0 && push!(out, st.wild)
    return ws.net_cache[key] = out
end

function lookup!(
        idx::DiscrimNet, buf::SmallV{Int32}, ws::RuleWorkspace,
        x::BasicSymbolic{SymReal}, sroot::Int32
    )
    empty!(buf)
    for σ in _net_go(idx, ws, Int32(1), sroot)
        append!(buf, idx.states[σ].finals)
    end
    # finals are disjoint across states; declaration order for apply
    sort!(buf)
    return buf
end


# Lazily create / reset the engine for rule `id` at `sroot`.
function _engine_for!(ws::RuleWorkspace, id::Int32, sroot::Int32)
    eng = ws.engines[id]
    if eng === nothing
        rule = ws.set.rules[id]
        eng = MatchEngine(
            rule.pat, ws.subj, sroot, rule.constraints;
            maxsteps = ws.maxsteps, params = ws.params
        )
        ws.engines[id] = eng
    else
        # resync before reset: `_init_root!` may resolve param-headed
        # plans against the params table
        eng.params = ws.params
        reset!(eng, ws.subj, sroot)
        eng.maxsteps = ws.maxsteps
    end
    return eng
end

"""
    (ws::RuleWorkspace)(x) -> Union{expr′, nothing}

The rewriter callable: bucket-lookup the candidates for `x`, `reset!`
each surviving rule's engine to the shared subject IR, first match wins.
A callable rhs returning `nothing` falls through to the next candidate.
"""
function (ws::RuleWorkspace)(x::BasicSymbolic{SymReal})
    return _apply_site!(ws, x, populate_ir!(ws.subj, x))
end

# The ws() body with a precomputed root — IR-driven passes already know
# the node index and skip `populate_ir!` entirely for interned nodes.
function _apply_site!(
        ws::RuleWorkspace, x::BasicSymbolic{SymReal}, sroot::Int32
    )
    rs = ws.set
    ids = lookup!(rs.index, ws.candbuf, ws, x, sroot)
    isempty(ids) && return nothing
    @inbounds for i in eachindex(ids)
        id = ids[i]
        eng = _engine_for!(ws, id, sroot)
        next_match!(eng) || continue
        y = _apply_rhs(rs.rules[id], eng)
        y === nothing || return y
    end
    return nothing
end

###
### Native rewrite pass (§6)
###

# Apply the workspace at one site; `nothing` keeps `x`, a result is
# Const-wrapped (callable rhs's may return non-symbolic values).
@inline function _apply_site(
        ws::RuleWorkspace, x::BasicSymbolic{SymReal}, sroot::Int32
    )
    y = _apply_site!(ws, x, sroot)
    return y === nothing ? x : Const{SymReal}(y)
end
@inline _apply_site(ws::RuleWorkspace, x::BasicSymbolic{SymReal}) =
    _apply_site(ws, x, populate_ir!(ws.subj, x))

"""
    $TYPEDSIGNATURES

The MatchMaker-native rewrite pass. `order = :post` (the default)
sweeps `ws.subj` postorder — interning dedups shared subterms and only
changed nodes rebuild. `order = :pre` applies the workspace before
descending into the result (same semantics as `Rewriters.Prewalk`).
"""
function rewrite(
        ws::RuleWorkspace, expr::BasicSymbolic{SymReal};
        order::Symbol = :post
    )
    order === :post && return _rewrite_post(ws, expr)
    order === :pre && return _rewrite_pre(ws, expr)
    throw(ArgumentError(lazy"order must be :pre or :post, got: $order"))
end

# Linear postorder sweep over ws.subj — `symbols` indexes children
# before parents, interning dedups shared subterms, and `ws(x)`
# populating new terms appends beyond `n` (next-iteration nodes).
# One sweep node: rebuild `subj[i]` over the current child `out`s and
# apply the site, returning the node's new value. `outneighbors` are
# `arguments()` order (IRStructure invariant) and children are
# interned — compare/rebuild against `subj[nbs[j]]` directly rather
# than paying `arguments(t)` (on AddMul that rebuilds Mul/^ terms per
# dict entry).
function _rewrite_eval!(
        ws::RuleWorkspace, out::Vector{BasicSymbolic{SymReal}}, i::Int32
    )
    subj = ws.subj
    t = subj[i]
    iscall(t) || return _apply_site(ws, t, i)
    nbs = Graphs.outneighbors(subj.dependency_graph, i)
    op = operation(t)
    argstart = op isa BasicSymbolic{SymReal} ? 2 : 1
    newop = argstart == 2 ? unwrap_const(out[nbs[1]]) : op
    newargs = nothing
    for (k, j) in enumerate(argstart:length(nbs))
        na = out[nbs[j]]
        na === subj[nbs[j]] && continue
        if newargs === nothing
            newargs = ArgsT{SymReal}()
            sizehint!(newargs, length(nbs) - argstart + 1)
            for jj in argstart:length(nbs)
                push!(newargs, subj[nbs[jj]])
            end
        end
        newargs[k] = na
    end
    if newargs === nothing && newop === op
        # unchanged — the node is already interned at index i
        return _apply_site(ws, t, i)
    end
    if newargs === nothing
        newargs = ArgsT{SymReal}()
        sizehint!(newargs, length(nbs) - argstart + 1)
        for jj in argstart:length(nbs)
            push!(newargs, subj[nbs[jj]])
        end
    end
    x = maketerm(typeof(t), newop, newargs, metadata(t))
    return _apply_site(ws, x, populate_ir!(subj, x))
end

# `ws.subj` accumulates across passes — `get_reachability` bounds the
# sweep to the current expression's subtree (children precede parents,
# and `sroot` itself is excluded — eval it last).
function _rewrite_post(ws::RuleWorkspace, expr::BasicSymbolic{SymReal})
    subj = ws.subj
    sroot = populate_ir!(subj, expr)
    out = Vector{BasicSymbolic{SymReal}}(undef, length(subj))
    for i in get_reachability(subj, sroot)
        out[i] = _rewrite_eval!(ws, out, i)
    end
    out[sroot] = _rewrite_eval!(ws, out, sroot)
    return out[sroot]
end

# Pre-order: apply ws at a node, then descend into the result — frames
# hold (orig, ws-result, next-child-idx); `out` collects rewritten
# children for the parent's rebuild; `memo` dedups shared subterms.
function _rewrite_pre(ws::RuleWorkspace, x::BasicSymbolic{SymReal})
    out = BasicSymbolic{SymReal}[]
    stk = Tuple{BasicSymbolic{SymReal}, BasicSymbolic{SymReal}, Int}[
        (x, x, 0),
    ]
    memo = IdDict{BasicSymbolic{SymReal}, BasicSymbolic{SymReal}}()
    while !isempty(stk)
        (orig, cur, i) = stk[end]
        if i == 0
            if haskey(memo, orig)
                pop!(stk)
                push!(out, memo[orig])
                continue
            end
            cur = _apply_site(ws, orig)
            if iscall(cur)
                stk[end] = (orig, cur, 1)
            else
                pop!(stk)
                memo[orig] = cur
                push!(out, cur)
            end
            continue
        end
        args = arguments(cur)
        if i <= length(args)
            stk[end] = (orig, cur, i + 1)
            push!(stk, (args[i], args[i], 0))
            continue
        end
        nargs = length(args)
        newargs = nothing
        for k in 1:nargs
            na = out[end - nargs + k]
            na === args[k] && continue
            if newargs === nothing
                newargs = copy(parent(args))::ArgsT{SymReal}
            end
            newargs[k] = na
        end
        resize!(out, length(out) - nargs)
        y = newargs === nothing ? cur : maketerm(
                typeof(cur), operation(cur), newargs, metadata(cur)
            )
        pop!(stk)
        memo[orig] = y
        push!(out, y)
    end
    return out[1]
end

"""
    $TYPEDSIGNATURES

Iterate [`rewrite`](@ref) to a fixed point: the workspace `IRStructure`
accumulates across iterations, and each sweep re-evaluates only
changed-node ancestors plus new nodes (dirty propagation). A term seen
twice ends the loop; `maxiterations` bounds it outright.
"""
function fixpoint_rewrite(
        ws::RuleWorkspace, expr::BasicSymbolic{SymReal};
        maxiterations::Int = 10_000, order::Symbol = :post
    )
    if order === :post
        return _fixpoint_post(ws, expr, maxiterations)
    end
    order === :pre ||
        throw(ArgumentError(lazy"order must be :pre or :post, got: $order"))
    seen = Base.IdSet{BasicSymbolic{SymReal}}()
    x = expr
    for _ in 1:maxiterations
        x′ = rewrite(ws, x; order)
        isequal(x′, x) && return x
        x′ in seen && return x′
        push!(seen, x)
        x = x′
    end
    return x
end

# Mark each selected root and its descendants together so the visited
# mask can skip whole subtrees — and schedule the still-unevaled nodes
# for the next sweep, children before parents.
function _live_walk!(
        live::BitVector, stale::BitSet, reach::Vector{Int32},
        out::Vector{BasicSymbolic{SymReal}}, evaled::BitVector,
        subj::IRStructure{SymReal}, i::Integer
    )
    resize!(live, length(subj))
    resize!(evaled, length(subj))
    resize!(out, length(subj))
    empty!(reach)
    SymbolicUtils.get_reachability!(reach, subj, Int32(i); visited = live)
    for j in reach
        evaled[j] && continue
        out[j] = subj[j]
        push!(stale, j)
    end
    # `get_reachability!` marks `i` visited but doesn't yield it
    evaled[i] || (out[i] = subj[i]; push!(stale, i))
    return nothing
end

# §7 incremental fixpoint: `out[i]` persists the latest rewrite result
# of node `i` across iterations — `out[i]` *is* `rewrite(subj[i])`, so
# the iterate chain `x ↦ out[node(x)]` advances by reading; evaluation
# is only needed when the chain reaches a node that is unevaled or
# stale (a child's `out` changed). Each sweep re-evaluates only the
# direct parents of nodes whose `out` changed plus newly interned
# nodes — transitivity follows from parents being marked as their own
# children modify — O(Δ·depth) instead of a full re-walk. Pattern
# children index lower than parents (postorder interning), so
# ascending `dirty` order evaluates descendants first.
function _fixpoint_post(
        ws::RuleWorkspace, expr::BasicSymbolic{SymReal}, maxiterations::Int
    )
    subj = ws.subj
    g = subj.dependency_graph
    sroot = populate_ir!(subj, expr)
    n = Int32(length(subj))
    out = Vector{BasicSymbolic{SymReal}}(undef, n)
    for i in Int32(1):n
        out[i] = subj[i]
    end
    evaled = falses(n)
    # live = nodes of the current expression and terms reached by the
    # rewrite chain — stale nodes left in `subj` by earlier passes and
    # discarded intermediates interned by dispatch lookups are never
    # evaluated. `live` doubles as `get_reachability!`'s visited mask;
    # `reach` is the shared scratch for its postorder (which excludes
    # `sroot` itself — pushed explicitly).
    live = falses(n)
    reach = Int32[]
    dirty = SymbolicUtils.get_reachability!(reach, subj, sroot; visited = live)
    push!(dirty, sroot)
    modified = Int32[]
    stale = BitSet()
    seen = Base.IdSet{BasicSymbolic{SymReal}}()
    steps = 0
    while steps < maxiterations
        # — eval phase: re-derive `out` for dirty nodes, ascending —
        empty!(modified)
        empty!(stale)
        sizehint!(stale, length(subj))
        for i in dirty
            new = _rewrite_eval!(ws, out, i)
            if new !== out[i]
                out[i] = new
                push!(modified, i)
            end
            evaled[i] = true
        end
        # stale = direct parents of modified — a node is stale iff a
        # child's `out` changed; the cascade covers transitivity (same
        # idea as IRStructure's `non_canonical_idxs` marking). Hashconsing
        # means inneighbors can name old nodes sharing a subterm —
        # restrict to `live` so earlier passes' nodes stay untouched.
        resize!(live, length(subj))
        for i in modified
            for j in Graphs.inneighbors(g, i)
                live[j] && push!(stale, j)
            end
        end
        # — chain phase: follow `x ↦ out[node(x)]` while `out` is fresh —
        empty!(dirty)
        while true
            (evaled[sroot] && sroot ∉ stale) || break
            res = out[sroot]
            res in seen && return res
            out[sroot] === subj[sroot] && return res   # rewrite(res) = res
            push!(seen, res)
            steps += 1
            steps >= maxiterations && return res
            sroot = populate_ir!(subj, res)
            # `res`'s subtree may predate this pass — hashconsed nodes
            # from earlier expressions are live now but never evaled
            # under these params; schedule the unevaled ones so their
            # rules fire before their parents are visited.
            _live_walk!(live, stale, reach, out, evaled, subj, sroot)
        end
        # next sweep: stale ∪ halted chain head — `stale` is a BitSet,
        # so appending it yields `dirty` sorted + deduped
        push!(stale, sroot)
        append!(dirty, stale)
    end
    return out[sroot]
end
