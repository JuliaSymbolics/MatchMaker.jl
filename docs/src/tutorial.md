```@meta
CurrentModule = MatchMaker
```

# Tutorial

```@example tut
using MatchMaker, SymbolicUtils
using MatchMaker: RuleSet  # SymbolicUtils exports a different RuleSet
using SymbolicUtils: Sym, SymReal, FnType
@syms x y z a b s t p q
```

## Patterns and matching

A pattern is an ordinary expression containing *marker terms*. `slot`
matches one term; `segment` matches a run of arguments; `optional`
binds a default when absent:

```@example tut
pat = slot(a) + b * slot(t)
m = compile_pattern(pat)
match(m, x + b * z)
```

The same `Sym` in two markers is one variable — non-linear patterns
just work:

```@example tut
match(slot(a) + slot(a), x + x)
match(slot(a) + slot(a), x + y) # nothing — different values
```

## Enumerating matches

`match` gives the first; `matchall` gives every binding:

```@example tut
matchall(segment(s) + slot(t), x + y + z)
```

Collect lazily to skip the dict-building — `boundmatches` yields
frozen `BoundMatch` snapshots you index like dictionaries:

```@example tut
[bm[t] for bm in boundmatches(segment(s) + slot(t), x + y + z)]
```

## Occurrence search

`boundmatches_at` / `matches_at` answer "where does this pattern match
inside the subject" — `(bindings, subterm)` pairs, deduplicated by
shared structure:

```@example tut
collect(matches_at(sin(slot(a)), x + sin(y) * sin(z)))
```

## Instantiation

Feed bindings back into a template with `instantiate` — segments
splice into the parent argument list:

```@example tut
subst = match(segment(s) + slot(t), x + y + z)
instantiate(slot(t) + y, subst)
```

## Rewriting

`RuleSet` bundles `lhs => rhs` pairs —
each pair in a `CompiledRule[...]` literal compiles via [`mmrule`](@ref);
a `RuleWorkspace` owns the mutable state and is the rewriter callable:

```@example tut
rules = RuleSet(CompiledRule[
    slot(a) + slot(b) => slot(a) * slot(b),
    sin(slot(a)) => slot(a),
])
ws = RuleWorkspace(rules)
ws(x + y)          # first match wins: x + y → x * y
ws(sin(p + q))     # one rule application per call: → p + q
```

Rules needing `vars` or `constraints` still take an explicit
[`mmrule`](@ref) call, which mixes freely into the same literal.

`rewrite` walks the whole tree bottom-up; `fixpoint_rewrite` iterates
to a fixed point:

```@example tut
rewrite(ws, sin(x + y) * sin(p + q))
fixpoint_rewrite(ws, sin(x + y) + cos(p + q))
```

## Choosing a rule index

`RuleSet(rules, index)` picks the dispatch structure that selects
candidate rules at each site. Two are provided:

- **`BucketIndex`** (the default) buckets rules by root-head signature
  and checks a subject's root in O(1). Tiny build cost; the right
  default for small and medium rule sets.
- **`DiscrimNet`** builds a shared trie over every pattern's preorder
  obligations. It pays more up front, but survives better where many
  rules share a root head yet differ in literals or deeper structure —
  the shape of real simplify rule sets at tens-to-hundreds of rules.
  It only ever *over*-approximates candidates (the match engine still
  verifies each survivor), so it is never less correct, and in practice
  never slower once the net amortizes.

```@example tut
net_rules = RuleSet(CompiledRule[
    slot(a) + slot(b) => slot(a) * slot(b),
    sin(slot(a)) => slot(a),
], DiscrimNet)
ws_net = RuleWorkspace(net_rules)
ws_net(x + y)
```

## Operation traits

Symbolic heads need declared traits — `set_operation_traits` marks a
function `Sym` associative/commutative so the matcher can reorder and
flatten:

```@example tut
myop = Sym{SymReal}(:myop; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
set_operation_traits(myop; associative = true)
match(myop(segment(s), slot(t)), myop(x, y, z))
```

## Parameters (`param`)

A `param` marker is a literal whose value lives outside the pattern,
in a `params` table read at match time — bind nothing, recompile
nothing: swap the table and the same compiled rules match the new
value. A workspace's table is set with `params` and replaced with
[`set_params!`](@ref); `param` in the rhs splices the resolved value:

```@example tut
rules = RuleSet(CompiledRule[
    mmrule(param(t) * slot(a) + param(t) * slot(b) =>
           param(t) * (slot(a) + slot(b))),
])
ws = RuleWorkspace(rules; params = Dict(:t => y))
ws(y * x + y * z)          # factors the y-terms
set_params!(ws, Dict(:t => z))
ws(z * x + z * p)          # same compiled rule — targets z now
```

`param` also works as a call head — the resolved operation's traits
pick the match semantics at runtime, so one pattern covers heads of
different kinds:

```@example tut
op = Sym{SymReal}(:op; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
ph = compile_pattern(term(param(op), slot(a), slot(b)))
match(ph, x + y; params = Dict(:op => (+)))   # AC: any arg order
match(ph, p * q; params = Dict(:op => (*)))   # * instead
```

`param` terms also splice into `instantiate` templates (via the
`params` kwarg), contribute live values inside `Constraint` `vars`,
and can serve as `slotspec` defaults — see
[Runtime parameters](@ref) in the guide for the full list. An unset
param is an `ArgumentError` — a usage error, not a match failure.
