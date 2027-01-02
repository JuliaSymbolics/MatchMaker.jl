using Test
using MatchMaker
using MatchMaker: RuleSet
using SymbolicUtils
using SymbolicUtils: Sym, SymReal, FnType, BasicSymbolic, issym
import SymbolicUtils.Rewriters
using SymbolicUtils.Rewriters:
    Chain, RestartedChain, IfElse, Postwalk, Prewalk, Fixpoint, Empty

const CS = SymbolicUtils.Const{SymReal}

@testset "rule objects + workspace" begin
    @syms x y z a b s t v p q r w u

    # mmrule: template rhs compiles to RhsPlan, callables to RhsT
    r1 = mmrule(slot(a) + slot(b) => slot(a) * slot(b))
    @test r1.rhs isa RhsPlan
    r2 = mmrule(slot(a) + slot(b) => (v -> v[slot(a)]))
    @test r2.rhs isa RhsT
    # rhs var must be an lhs var
    @test_throws ArgumentError mmrule(slot(a) => slot(b))

    # Pair -> CompiledRule convert: bare pairs in typed literals compile
    # through mmrule (no `vars`/`constraints`, but mixable with them)
    rules = @inferred CompiledRule[
        sin(slot(a)) => slot(a),
        slot(a) + slot(b) => (v -> v[slot(a)]),
        mmrule(slot(a) * CS(2) => slot(a) + slot(a)),
    ]
    @test rules isa Vector{CompiledRule}
    @test rules[1].rhs isa RhsPlan
    @test rules[2].rhs isa RhsT
    @test_throws ArgumentError CompiledRule[slot(a) => slot(b)]
    ws_pairs = RuleWorkspace(RuleSet(rules))
    @test isequal(ws_pairs(sin(x)), x)
    # callable returns the arg bound to a (order is process-dependent)
    @test any(Base.Fix1(isequal, ws_pairs(x + y)), (x, y))
    # setindex!/push! into Vector{CompiledRule} convert pairs too
    rules2 = CompiledRule[]
    push!(rules2, sin(slot(a)) => slot(a))
    rules2[1] = cos(slot(a)) => slot(a)
    @test rules2[1] isa CompiledRule
    @test isequal(RuleWorkspace(RuleSet(rules2))(cos(x)), x)

    # workspace callable: first match in declaration order
    rs = RuleSet(
        CompiledRule[
            mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
            mmrule(segment(s) + slot(t) => segment(s)),
            mmrule(slot(a) * CS(2) => slot(a) + slot(a)),
        ]
    )
    ws = RuleWorkspace(rs)
    @test isequal(ws(x + y), x * y)
    # r2 fires through identity coercion (§4.6): the non-+ call is its
    # own singleton argument, so t binds it and s captures the empty
    # sum — materializing as the + identity 0
    @test isequal(ws(CS(2) * x), CS(0))
    # r2 on a +-subject: t binds one arg, s captures the other three —
    # which arg t takes is process-dependent, so any 3-of-4 subset is a
    # valid result
    rw = ws(x + y + z + w)
    @test any(
        Base.Fix1(isequal, rw),
        (x + y + z, x + y + w, x + z + w, y + z + w),
    )
    @test isequal(ws(x * y), CS(0))             # same singleton coercion
    @test isequal(ws(CS(5)), CS(0))             # atoms coerce too

    # non-callable rhs is wrapped as a literal Const (#7)
    ws_const = RuleWorkspace(
        RuleSet(CompiledRule[mmrule(slot(a) + 1 => 0)])
    )
    @test isequal(ws_const(x + 1), CS(0))
    @test ws_const(x + y) === nothing

    # …and combines with a value-checking slotspec for the exp(0) recipe
    zero_only = mmrule(
        exp(slot(u)) => 0;
        vars = Dict(u => slotspec(t -> isequal(t, CS(0)))),
    )
    ws_zero = RuleWorkspace(RuleSet(CompiledRule[zero_only]))
    @test isequal(ws_zero(exp(CS(0))), CS(0))
    @test ws_zero(exp(CS(1))) === nothing

    # callable rhs: `nothing` falls through to the next rule
    only_equal = mmrule(
        slot(a) + slot(b) =>
            (
            view -> isequal(view[slot(a)], view[slot(b)]) ?
                CS(2) * view[slot(a)] : nothing
        )
    )
    mul = mmrule(slot(a) + slot(b) => slot(a) * slot(b))
    ws2 = RuleWorkspace(RuleSet(CompiledRule[only_equal, mul]))
    @test isequal(ws2(x + y), x * y)   # callable -> nothing -> r2 fires
    e = x + x
    @test ws2(e) === nothing           # x+x is a Mul — no + head

    # same engine is reset and reused across sites — bindings don't leak
    rs3 = RuleSet(
        CompiledRule[
            mmrule(slot(a) + slot(b) => slot(b)),
        ]
    )
    pat_ab = compile_pattern(slot(a) + slot(b))
    ws3 = RuleWorkspace(rs3)
    # canonical Add arg order is process-dependent — compare against the
    # matcher's own first result rather than a literal argument
    @test isequal(ws3(x + y), match(pat_ab, x + y)[b])
    @test isequal(ws3(p + q), match(pat_ab, p + q)[b])

    # reset! clears the prior match's bindings before re-searching
    eng = MatchEngine(pat_ab, x + y, Constraint[])
    @test next_match!(eng)
    @test any(v -> v != 0, eng.binds.node)         # match leaves binds
    reset!(eng, eng.subj, populate_ir!(eng.subj, p + q))
    @test all(v -> v == 0, eng.binds.node)         # cleared by reset
    @test next_match!(eng)                          # fresh search re-binds
    @test isequal(eng.subj[eng.binds.node[pat_ab.var_of[b]]], match(pat_ab, p + q)[b])

    # workspace bounded reuse: buffer plateaus, no per-site engine alloc
    ws3(x + y); ws3(p + q)
    e1 = ws3.engines[1]
    ws3(a + b)
    @test ws3.engines[1] === e1

    # maxsteps: a tiny budget ends the search with no result
    ws4 = RuleWorkspace(rs3; maxsteps = 0)
    @test ws4(x + y) === nothing
    ws4.maxsteps = typemax(Int)
    @test isequal(ws4(x + y), match(pat_ab, x + y)[b])
end

@testset "set_rhs!" begin
    @syms x y a b

    rs = RuleSet(CompiledRule[mmrule(slot(a) + slot(b) => slot(a) * slot(b))])
    ws = RuleWorkspace(rs)
    @test isequal(ws(x + y), x * y)

    # canonical Add arg order is process-dependent — compare against the
    # matcher's own first result rather than a literal argument
    m_ab = match(compile_pattern(slot(a) + slot(b)), x + y)

    # the rhs swap keeps the workspace's engine valid
    eng = ws.engines[1]
    set_rhs!(rs, 1, slot(a) - slot(b))
    @test rs.rules[1].rhs isa RhsPlan
    @test isequal(ws(x + y), m_ab[a] - m_ab[b])
    @test ws.engines[1] === eng

    # callable rhs via the workspace convenience method
    @test set_rhs!(ws, 1, v -> v[slot(a)]^2) === ws
    @test rs.rules[1].rhs isa RhsT
    @test isequal(ws(x + y), m_ab[a]^2)

    # non-callable rhs wraps as a literal Const
    set_rhs!(rs, 1, 0)
    @test isequal(ws(x + y), CS(0))

    # rhs var must be an lhs var; bad index propagates
    @test_throws ArgumentError set_rhs!(rs, 1, slot(x))
    @test_throws BoundsError set_rhs!(rs, 2, CS(1))

    # copy forks the rules vector but shares the pattern-derived index
    rs2 = copy(rs)
    @test rs2.index === rs.index
    @test rs2.rules !== rs.rules
    @test rs2.rules[1] === rs.rules[1]
    set_rhs!(rs2, 1, slot(a) + slot(b) + CS(1))
    @test isequal(RuleWorkspace(rs2)(x + y), x + y + 1)
    @test isequal(ws(x + y), CS(0))          # original untouched

    # same under DiscrimNet
    rsn = RuleSet(
        CompiledRule[mmrule(slot(a) + slot(b) => slot(a) * slot(b))],
        DiscrimNet
    )
    wsn = RuleWorkspace(rsn)
    @test isequal(wsn(x + y), x * y)
    set_rhs!(wsn, 1, slot(a) - slot(b))
    @test isequal(wsn(x + y), m_ab[a] - m_ab[b])
    @test copy(rsn).index === rsn.index

    # CompiledRule is immutable — copy is identity
    @test copy(rs.rules[1]) === rs.rules[1]
end

@testset "bucket index" begin
    @syms x y z a b s t f(x)

    r_add = mmrule(slot(a) + slot(b) => slot(a))
    r_mul = mmrule(slot(a) * slot(b) => slot(a))
    r_any = mmrule(slot(a) => a)                 # bare slot — any node
    r_leaf = mmrule(CS(3) => CS(4))              # literal root
    rs = RuleSet(CompiledRule[r_add, r_mul, r_any, r_leaf])
    idx = rs.index

    @test haskey(idx.by_op, +) && haskey(idx.by_op, *)
    @test length(idx.any_head) == 1              # bare slot rule
    @test length(idx.leaf_rules) == 1            # literal rule

    buf = SymbolicUtils.SmallV{Int32}()
    ws = RuleWorkspace(rs)
    sr(t) = populate_ir!(ws.subj, t)
    MatchMaker.lookup!(idx, buf, ws, x + y, sr(x + y))
    @test Set(collect(buf)) == Set(Int32[1, 3])  # + bucket + any_head
    MatchMaker.lookup!(idx, buf, ws, x * y, sr(x * y))
    @test Set(collect(buf)) == Set(Int32[2, 3])  # * bucket + any_head
    MatchMaker.lookup!(idx, buf, ws, CS(3), sr(CS(3)))
    @test Set(collect(buf)) == Set(Int32[3, 4])  # leaf + any_head

    # arity filters candidates: a+b needs exactly 2 args
    MatchMaker.lookup!(idx, buf, ws, x + y + z, sr(x + y + z))
    @test collect(buf) == Int32[3]               # only any_head survives
    MatchMaker.lookup!(idx, buf, ws, x * y * z, sr(x * y * z))
    @test collect(buf) == Int32[3]               # a*b is 2-factor — filtered

    # head-slot pattern lands in any_head
    fh = Sym{SymReal}(:fh; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    r_hd = mmrule(
        slot(f)(slot(a)) => slot(a);
        vars = Dict(a => slotspec())
    )
    idx2 = RuleSet(CompiledRule[r_hd]).index
    @test collect(idx2.any_head) == Int32[1]
end

@testset "rewrite pass" begin
    @syms x y z a b p q h(a, b)

    r_mul = mmrule(slot(a) + slot(b) => slot(a) * slot(b))
    rs = RuleSet(CompiledRule[r_mul])
    ws = RuleWorkspace(rs)

    # bottom-up: adds nested under a non-AC head rewrite before the parent
    subj = h(x + y, p + q)
    @test isequal(rewrite(ws, subj), h(x * y, p * q))

    # unchanged nodes keep interned identity — only ancestors rebuild
    @test rewrite(ws, x * y) === (x * y)
    @test rewrite(ws, x) === x

    # :pre vs :post differ on whether the parent sees original children:
    # h(x+y, x*y) — :pre parent sees unequal args, :post sees x*y==x*y
    ws_pair = RuleWorkspace(
        RuleSet(
            CompiledRule[
                r_mul,
                mmrule(h(slot(a), slot(a)) => slot(a)),   # non-linear h rule
            ]
        )
    )
    @test isequal(rewrite(ws_pair, h(x + y, x * y); order = :pre), h(x * y, x * y))
    @test isequal(rewrite(ws_pair, h(x + y, x * y); order = :post), x * y)
    @test_throws ArgumentError rewrite(ws_pair, x; order = :bogus)

    # callable rhs producing non-symbolic values gets Const-wrapped
    r_num = mmrule(CS(1) + slot(a) => (v -> 42))
    ws_num = RuleWorkspace(RuleSet(CompiledRule[r_num]))
    @test isequal(ws_num(CS(1) + x), CS(42))

    # fixpoint: iterate until stable — a+b -> a*b has no + left
    ws_mul = RuleWorkspace(rs)
    @test isequal(fixpoint_rewrite(ws_mul, x + y), x * y)

    # 2x+2y (canonical (x+y)+(x+y)) -> 2x*2y = 4xy in one pass
    nested = (x + y) + (x + y)
    got = fixpoint_rewrite(ws_mul, nested)
    @test isequal(got, CS(4) * x * y)
end

@testset "incremental fixpoint" begin
    @syms x y z a b s t p q w
    h = Sym{SymReal}(:h; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    g = Sym{SymReal}(:g; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})

    mkrules() = CompiledRule[
        mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
        mmrule(sin(slot(a)) => slot(a)),
        mmrule(h(slot(a), slot(b)) => slot(a)),
    ]
    # multi-iteration convergence — h strips after children rewrite
    @test isequal(
        fixpoint_rewrite(
            RuleWorkspace(RuleSet(mkrules())),
            h(sin(x + y), sin(p + q))
        ),
        x * y
    )
    # result is stable — re-running fixes nothing
    @test isequal(
        fixpoint_rewrite(RuleWorkspace(RuleSet(mkrules())), x * y),
        x * y
    )
    # :pre order still works via the naive loop
    @test isequal(
        fixpoint_rewrite(
            RuleWorkspace(RuleSet(mkrules())),
            h(sin(x + y), sin(p + q)); order = :pre
        ),
        x * y
    )

    # 2-cycle terminates on the first repeated term
    ws_cyc = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(slot(a) * slot(b) => slot(a) + slot(b)),
            ]
        )
    )
    r = fixpoint_rewrite(ws_cyc, x + y)
    @test isequal(r, x * y) || isequal(r, x + y)

    # 3-cycle terminates
    ws_cyc3 = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(slot(a) * slot(b) => h(slot(a), slot(b))),
                mmrule(h(slot(a), slot(b)) => slot(a) + slot(b)),
            ]
        )
    )
    @test fixpoint_rewrite(ws_cyc3, x + y) !== nothing

    # maxiterations bounds the loop
    @test fixpoint_rewrite(ws_cyc, x + y; maxiterations = 2) !== nothing

    # untyped slot: instantiated RHS keeps the bound value's symtype, so
    # cancellation isequal sees identical terms (#6)
    ws_untyped = RuleWorkspace(
        RuleSet(CompiledRule[mmrule(cos(-slot(s)) => cos(slot(s)))])
    )
    @test isequal(fixpoint_rewrite(ws_untyped, cos(-x) - cos(x)), CS(0))

    # dirty propagation: a convergent deep subject — results equal a
    # naive full-rewrite loop oracle
    ws_deep = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(sin(slot(a)) => slot(a)),
                mmrule(cos(slot(a)) => slot(a)),
                mmrule(h(slot(a), slot(b)) => slot(a)),
                mmrule(g(slot(a), slot(b)) => slot(a) * slot(b)),
            ]
        )
    )
    function naive_fp(ws, x)
        seen = Base.IdSet{BasicSymbolic{SymReal}}()
        for _ in 1:10_000
            x′ = rewrite(ws, x)
            isequal(x′, x) && return x
            x′ in seen && return x′
            push!(seen, x); x = x′
        end
        return x
    end
    ws_naive = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(sin(slot(a)) => slot(a)),
                mmrule(cos(slot(a)) => slot(a)),
                mmrule(h(slot(a), slot(b)) => slot(a)),
                mmrule(g(slot(a), slot(b)) => slot(a) * slot(b)),
            ]
        )
    )
    sub = h(sin(sin(sin(x + y))), cos(g(sin(p + q), sin(a + b)))) +
        sin(sin(w + z)) + g(cos(x + y), sin(p + q))
    @test isequal(fixpoint_rewrite(ws_deep, sub), naive_fp(ws_naive, sub))
end

@testset "fixpoint :post evaluates fresh descendants" begin
    # issue #12: a callable RHS builds a term whose *descendants* can
    # match (cos(a)*cos(a) canonicalizes to cos(a)^2). The incremental
    # sweeps must schedule freshly interned nodes, not just the chain
    # head, or the result is not a real fixed point.
    @syms p a
    rules = CompiledRule[
        mmrule(tan(slot(a)) => v -> sin(v[a]) / (cos(v[a]) * cos(v[a]))),
        mmrule(cos(slot(a))^2 => v -> 1 - sin(v[a])^2),
    ]
    post = fixpoint_rewrite(RuleWorkspace(RuleSet(rules)), tan(p))
    pre = fixpoint_rewrite(RuleWorkspace(RuleSet(rules)), tan(p); order = :pre)
    @test isequal(post, pre)
    # the fixpoint invariant: one more rewrite pass must be a no-op
    @test isequal(rewrite(RuleWorkspace(RuleSet(rules)), post), post)
end

@testset "fixpoint schedules shared children of fresh nodes" begin
    # `rewrite(ws, c)` interns `c` in `ws.subj` first; when the fixpoint
    # pass then interns `g(c)`, `c` is already "live" but never
    # evaluated this pass — `c => d` must still fire inside `g(c)`.
    @syms a c d f(x) g(x)
    rules = CompiledRule[mmrule(a => g(c)), mmrule(c => d)]
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(rules, idx))
        rewrite(ws, c)
        @test isequal(fixpoint_rewrite(ws, f(a)), f(g(d)))
    end
end

@testset "fixpoint skips discarded intermediates" begin
    # the dispatch lookup interns `f(g(sin(b)))` while applying rules
    # at `f(a)` — but the rule returns `e`, so `sin(b)` is part of a
    # discarded intermediate and must never be evaluated. If it were
    # scheduled, the guarded callable below would throw.
    @syms a b e f(x) g(x)
    flag = Ref(false)
    rules = CompiledRule[
        mmrule(a => (v -> (flag[] = true; g(sin(b))))),
        mmrule(f(g(sin(b))) => e),
        mmrule(
            sin(b) => (
                v -> flag[] ? error("evaluated a discarded node") : nothing
            )
        ),
    ]
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(rules, idx))
        flag[] = false
        ws(sin(b))          # intern sin(b) before the fixpoint pass
        @test isequal(fixpoint_rewrite(ws, f(a)), e)
    end
end

@testset "RhsPlan four-argument constructor" begin
    # param-free plans keep the pre-param signature — `param_names`
    # defaults to empty.
    @syms x
    rule = mmrule(x => x + 1)
    plan = rule.rhs::RhsPlan
    rebuilt = RhsPlan(plan.ir, plan.root, plan.vid_of, plan.updates)
    @test rebuilt.param_names == Symbol[]
    rs = RuleSet(CompiledRule[CompiledRule(rule.pat, rule.constraints, rebuilt)])
    @test isequal(rewrite(RuleWorkspace(rs), x), x + 1)
end

@testset "SU combinator compatibility" begin
    @syms x y z a b p q

    ws = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(slot(a) * slot(a) => slot(a)^CS(2)),
            ]
        )
    )

    # Postwalk/Prewalk apply the workspace per node
    @test isequal(Postwalk(ws)((x + y) * (p + q)), x * y * (p * q))
    # Chain: sequential pipeline
    @test isequal(Chain([ws])(x + y), x * y)
    # IfElse branches on the condition
    @test isequal(IfElse(v -> iscall(v), ws, v -> CS(0))(x + y), x * y)
    @test isequal(IfElse(v -> iscall(v), ws, v -> CS(0))(x), CS(0))
    # Fixpoint over the workspace: x+y -> x*y is stable after one pass
    @test isequal(Fixpoint(ws)(x + y), x * y)
    # PassThrough applies rw without recursing; If gates on a predicate
    @test Rewriters.PassThrough(ws)(x + y) |> isequal(x * y)
    @test Rewriters.If(v -> iscall(v), ws)(x + y) |> isequal(x * y)
    @test Rewriters.If(v -> iscall(v), ws)(x) === nothing
    # Empty never fires
    @test Empty()(x + y) === nothing
end

@testset "discrim net" begin
    @syms x y z a b s t w p q c
    h = Sym{SymReal}(:h; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    fh = Sym{SymReal}(:fh; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})

    rules = CompiledRule[
        mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
        mmrule(segment(s) + slot(t) => segment(s)),
        mmrule(slot(a) * CS(2) => slot(a) + slot(a)),
        mmrule(CS(1) + slot(a) => slot(a)),
        mmrule(h(slot(a), slot(b)) => slot(a)),
        mmrule(h(slot(a), CS(1)) => CS(0)),
        mmrule(sin(slot(a)) => slot(a)),
        mmrule(
            slot(fh)(slot(a), slot(b)) => slot(a);
            vars = Dict(fh => slotspec())
        ),
        mmrule(slot(a) * CS(1) => slot(a)),   # a*1 canonicalizes → bare slot
        mmrule(CS(3) => CS(4)),
    ]
    rs_b = RuleSet(rules)
    rs_n = RuleSet(rules, DiscrimNet)
    @test rs_n.index isa DiscrimNet

    ws_b = RuleWorkspace(rs_b)
    ws_n = RuleWorkspace(rs_n)
    buf = SymbolicUtils.SmallV{Int32}()
    surv(ws, t) = begin
        sr = populate_ir!(ws.subj, t)
        MatchMaker.lookup!(ws.set.index, buf, ws, t, sr)
        collect(buf)
    end

    # net is stricter than the root-only bucket check, never looser —
    # and both agree on what apply produces
    terms = [
        x + y, x + y + z, x * y, 2x * y, h(x, y), h(x, CS(1)),
        sin(x), fh(x, y), CS(3), x, CS(1) + x, CS(3) * y,
    ]
    for t in terms
        sb, sn = surv(ws_b, t), surv(ws_n, t)
        @test issorted(sn)
        @test sn ⊆ sb
        rb, rn = ws_b(t), ws_n(t)
        @test isequal(something(rb, t), something(rn, t))
    end

    # net confirms deterministic structure the bucket can't see:
    # literal children and leaf literals prune candidates. Rule 2
    # (`segment(s) + slot(t)`) survives through identity coercion —
    # `h(x, y)` is not a `+`-call, so it is its own singleton argument
    @test surv(ws_n, h(x, y)) == [2, 5, 8, 9]  # head-slot + bare slot ok,
    @test 6 ∉ surv(ws_n, h(x, y))           # but h(a,1) rejected at child
    @test 10 ∉ surv(ws_n, x)                # literal 3 vs leaf x

    # identity coercion (§4.6) fires rule 2 on the atom before either
    # the bare-slot or the literal rule: the singleton capture is empty,
    # materializing as the `+` identity
    @test isequal(ws_n(CS(3)), CS(0)) && isequal(ws_b(CS(3)), CS(0))

    # rewrite + fixpoint parity
    sub = h(sin(x + y), p * q) + cos(w) * (a + b + c) + sin(p + q)
    @test isequal(rewrite(ws_b, sub), rewrite(ws_n, sub))
    ws2b = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(sin(slot(a)) => slot(a)),
            ]
        )
    )
    ws2n = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(slot(a) + slot(b) => slot(a) * slot(b)),
                mmrule(sin(slot(a)) => slot(a)),
            ], DiscrimNet
        )
    )
    @test isequal(
        fixpoint_rewrite(ws2b, h(sin(x + y), sin(p + q))),
        fixpoint_rewrite(ws2n, h(sin(x + y), sin(p + q)))
    )

    # net_cache: a DAG-shared subterm evaluates once — h(x+y, x+y)
    # visits the same interned node from two trie states' descents
    ws3 = RuleWorkspace(
        RuleSet(
            CompiledRule[
                mmrule(h(slot(a), slot(a)) => slot(a)),
            ], DiscrimNet
        )
    )
    ws3(h(x + y, x + y))
    @test length(ws3.net_cache) > 0
    nbefore = length(ws3.net_cache)
    ws3(h(x + y, x + y))
    @test length(ws3.net_cache) == nbefore   # all memo hits
end

@testset "discrim net fuzz oracle" begin
    # REWRITING.md §9 milestone-3 oracle: net survivors ⊆ bucket
    # survivors (the net is strictly deeper), and `ws` apply results
    # identical, over randomized rule sets.
    @syms x y z a b s t w p q c u v
    using StableRNGs: StableRNG
    h = Sym{SymReal}(:h; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    g = Sym{SymReal}(:g; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    ATOMS = BasicSymbolic{SymReal}[x, y, z, CS(0), CS(1), CS(2), CS(3)]
    SLOTS = (a, b, c)
    HEADS = (+, *, h, g, sin, cos)
    subj_atoms = BasicSymbolic{SymReal}[x, y, z, CS(0), CS(1), CS(2), CS(3)]

    nargs(rng, op) = op === sin || op === cos ? 1 : rand(rng, 1:3)
    function rand_term(rng, depth)
        (depth <= 0 || rand(rng) < 0.3) && return rand(rng, subj_atoms)
        op = rand(rng, HEADS)
        args = BasicSymbolic{SymReal}[
            rand_term(rng, depth - 1)
                for _ in 1:nargs(rng, op)
        ]
        return op === (+) ? SymbolicUtils.add_worker(SymReal, args) :
            op === (*) ? SymbolicUtils.mul_worker(SymReal, args) : op(args...)
    end
    function rand_pat(rng, depth, vars)
        r = rand(rng)
        if depth <= 0 || r < 0.35
            return rand(rng, ATOMS)
        elseif r < 0.65
            vs = rand(rng, SLOTS)
            vars[vs] = get!(vars, vs, VarSpec.Slot(nothing, nothing))
            return slot(vs)
        else
            op = rand(rng, HEADS)
            args = BasicSymbolic{SymReal}[
                rand_pat(rng, depth - 1, vars)
                    for _ in 1:nargs(rng, op)
            ]
            return op === (+) ? +(args...) :
                op === (*) ? *(args...) : op(args...)
        end
    end

    buf = SymbolicUtils.SmallV{Int32}()
    for seed in 1:25
        rng = StableRNG(seed)
        rules = CompiledRule[]
        for _ in 1:6
            vars = Dict{BasicSymbolic{SymReal}, VarSpec.Type}()
            pat = rand_pat(rng, 3, vars)
            iscall(pat) || issym(pat) || continue
            push!(rules, mmrule(pat => pat; vars))
        end
        isempty(rules) && continue
        rs_b = RuleSet(rules)
        rs_n = RuleSet(rules, DiscrimNet)
        ws_b, ws_n = RuleWorkspace(rs_b), RuleWorkspace(rs_n)
        for _ in 1:8
            t = rand_term(rng, 3)
            sr_b = populate_ir!(ws_b.subj, t)
            MatchMaker.lookup!(rs_b.index, buf, ws_b, t, sr_b)
            sb = collect(buf)
            sr_n = populate_ir!(ws_n.subj, t)
            MatchMaker.lookup!(rs_n.index, buf, ws_n, t, sr_n)
            sn = collect(buf)
            @test issorted(sn)
            @test sn ⊆ sb
            rb, rn = ws_b(t), ws_n(t)
            @test isequal(something(rb, t), something(rn, t))
        end
    end
end

@testset "identity coercion candidate selection (issues #26, #27)" begin
    # AC/A-rooted patterns match non-op-call subjects — or subject
    # subtrees — through singleton identity coercion (§4.6). Both
    # indexes must surface such rules as candidates wherever the engine
    # would match, or the rule silently stops firing.
    @syms x y z a b
    @syms f(x)::Real g(x)::Real

    vars = Dict(a => slotspec(default = 0))
    rule_opt = mmrule(f(slot(x) + optional(a)) => (v -> (v[x], v[a])); vars)

    # the callable rhs's Julia tuple is Const-wrapped on return — compare
    # as a symbolic `tuple` call
    istuplecall(r, args...) =
        iscall(r) && operation(r) === tuple &&
        isequal(collect(arguments(r)), collect(Any, args))

    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_opt], idx))
        # the issue reproduction: bare leaf where the pattern expects a sum
        @test istuplecall(ws(f(x)), x, CS(0))
        # a non-+ call coerces the same way
        @test istuplecall(ws(f(g(x))), g(x), CS(0))
        # the inverse-Laplace shape: 1/(x + optional(a)) against 1/x
        ws_inv = RuleWorkspace(
            RuleSet(
                CompiledRule[
                    mmrule(
                        1 / (slot(x) + optional(a)) => (v -> (v[x], v[a])); vars
                    ),
                ], idx
            )
        )
        @test istuplecall(ws_inv(1 / x), x, CS(0))
    end

    # root-level coercion: the AC node is the pattern root itself
    rule_root = mmrule(slot(x) + optional(a) => (v -> (v[x], v[a])); vars)
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_root], idx))
        @test istuplecall(ws(x), x, CS(0))
        # arity bounds still apply to the singleton: two non-optional
        # slots can't consume one coerced argument
        ws2 = RuleWorkspace(
            RuleSet(
                CompiledRule[
                    mmrule(
                        slot(x) + slot(y) + optional(a) =>
                            (v -> (v[x], v[y], v[a])); vars
                    ),
                ], idx
            )
        )
        @test ws2(x) === nothing
        @test ws2(x + y) !== nothing
    end

    # coercion candidates are over-approximate but never wrong: the
    # engine still rejects when the singleton doesn't satisfy the pattern
    rule_xy = mmrule(f(slot(x) + slot(y)) => (v -> (v[x], v[y])))
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_xy], idx))
        @test ws(f(z)) === nothing
    end

    # `*` coerces with identity 1
    vars1 = Dict(a => slotspec(default = 1))
    rule_mul = mmrule(f(slot(x) * optional(a)) => (v -> (v[x], v[a])); vars = vars1)
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_mul], idx))
        @test istuplecall(ws(f(x)), x, CS(1))
    end

    # issue #27 reproduction: root-level `*` against a bare-leaf subject
    rule_mul_root = mmrule(slot(x) * optional(a) => (v -> (v[x], v[a])); vars = vars1)
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_mul_root], idx))
        @test istuplecall(ws(x), x, CS(1))
    end

    # custom associative symbolic head with a declared identity
    fh = Sym{SymReal}(:fh; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    fh = set_operation_traits(fh; associative = true, identity = 0)
    fg = Sym{SymReal}(:fg; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    fg = set_operation_traits(fg; associative = true)   # no identity
    rule_custom = mmrule(fh(slot(x), optional(a)) => (v -> (v[x], v[a])); vars)
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_custom], idx))
        # leaf coerces under the custom head…
        @test istuplecall(ws(x), x, CS(0))
        # …and so does a different head's call
        @test istuplecall(ws(g(x)), g(x), CS(0))
        # associative head without an identity never coerces
        ws_no = RuleWorkspace(
            RuleSet(
                CompiledRule[mmrule(fg(slot(x), slot(y)) => (v -> v[x]))], idx
            )
        )
        @test ws_no(x) === nothing
    end

    # parity with matchall semantics at the same sites
    pat = compile_pattern(f(slot(x) + optional(a)); vars)
    @test !isempty(matchall(pat, f(x)))
    pat_root = compile_pattern(slot(x) + optional(a); vars)
    @test !isempty(matchall(pat_root, x))
end

@testset "flattening-arity candidate selection (issue #29)" begin
    # Under a statically associative head the engine flattens nested
    # same-op subject args (§4.5), so the effective arity can exceed the
    # syntactic one. Both indexes must nominate same-op subjects without
    # trusting the syntactic arity lower bound — or a rule silently
    # never fires on nested subjects.
    @syms x y z w

    fh = Sym{SymReal}(:fh; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
    fh = set_operation_traits(fh; associative = true, identity = 0)
    fg = Sym{SymReal}(:fg; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})

    istuplecall2(r, args...) =
        iscall(r) && operation(r) === tuple &&
        isequal(collect(arguments(r)), collect(Any, args))

    # the issue reproduction: 3-slot pattern against syntactic-arity-2
    # subject that flattens to 3
    rule3 = mmrule(fh(slot(x), slot(y), slot(z)) => (v -> (v[x], v[y], v[z])))
    subject_nested = fh(x, fh(y, z))
    @test !isempty(matchall(rule3.pat, subject_nested))
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule3], idx))
        @test istuplecall2(ws(subject_nested), x, y, z)
        # deeper nesting flattens to 4 args > 3 slots: no match
        @test ws(fh(x, fh(y, fh(z, w)))) === nothing
    end

    # the upper arity bound still applies: syntactic arity above hi can
    # never flatten down
    rule_hi = mmrule(fh(slot(x), slot(y)) => (v -> (v[x], v[y])))
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_hi], idx))
        # flattens to 3 args > 2 slots: no match
        @test ws(fh(x, fh(y, z))) === nothing
        # syntactic 4 > hi: correctly rejected without ever nominating
        @test ws(fh(x, y, z, w)) === nothing
        @test istuplecall2(ws(fh(x, y)), x, y)
    end

    # over-nomination is benign: flat subjects that don't satisfy the
    # pattern are still rejected by the engine
    rule_exact3 = mmrule(
        fh(slot(x), slot(y), slot(z)) => (v -> (v[x], v[y], v[z]))
    )
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_exact3], idx))
        @test ws(fh(x, y)) === nothing            # only 2 flat args
        @test ws(fh(x, fh(y, z), w)) === nothing  # 4 flat args > 3 slots
    end

    # a non-associative-head rule on the same subject shape still obeys
    # the syntactic bounds — no over-nomination regression
    rule_free = mmrule(fg(slot(x), slot(y), slot(z)) => (v -> v[x]))
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_free], idx))
        @test ws(fg(x, fg(y, z))) === nothing
    end

    # flattening and coercion coexist: a leaf still coerces when the
    # bounds allow exactly one argument (§4.6), while a nested subject
    # over the same head flattens and is rejected by the engine
    vars1 = Dict(w => slotspec(default = 0))
    rule_coerce = mmrule(fh(slot(x), optional(w)) => (v -> (v[x], v[w])); vars = vars1)
    for idx in (BucketIndex, DiscrimNet)
        ws = RuleWorkspace(RuleSet(CompiledRule[rule_coerce], idx))
        @test istuplecall2(ws(x), x, CS(0))           # leaf coercion
        # a flat same-op pair matches with the optional consuming the
        # second argument (consume-first enumeration order, §4.7)
        @test istuplecall2(ws(fh(x, y)), x, y) || istuplecall2(ws(fh(x, y)), y, x)
        # 3 flat args can't be consumed by 1 slot + 1 optional
        @test ws(fh(x, fh(y, z))) === nothing
    end
end
