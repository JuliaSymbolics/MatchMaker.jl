```@meta
CurrentModule = MatchMaker
```

# MatchMaker.jl user guide

MatchPy-style symbolic pattern matching for
[SymbolicUtils.jl](https://github.com/JuliaSymbolics/SymbolicUtils.jl):
literals, slots, sequence captures, optional positions, and
associative/commutative (AC) matching with deterministic enumeration.

```@example guide
using MatchMaker, SymbolicUtils
using SymbolicUtils: Sym, SymReal, FnType
```

## Patterns

A pattern is an ordinary `BasicSymbolic{SymReal}` expression containing
*marker terms* — calls to the marker functions `slot`, `segment`, and
`optional` wrapping a plain symbolic variable:

```@example guide
@syms x y z a b s t p q u v c

slot(a)        # matches exactly one term        (MatchPy Wildcard.dot)
segment(s)     # matches a run of ≥0 args        (MatchPy Wildcard.star/plus)
optional(a)    # may be absent, binding a default (MatchPy Optional)
param(a)       # not a variable — a literal resolved from `params` at match time
```

Everything else in the pattern is matched literally: other calls match
subject calls with the same operation, plain syms match themselves.

```@example guide
pat = slot(a) + b * slot(t)          # a + b*t — b is a literal here
m = compile_pattern(pat)
match(m, x + b * z)                  # MarkersMap(a => x, t => z)
```

Marker terms can be built inline (`slot(a)`) or declared up front with
[`@slots`](@ref)/[`@segments`](@ref), which create the variable and bind
its marker form in one call:

```@example guide
@slots a::Real b    # a ≡ slot(a), b ≡ slot(b) — already markers
@segments s         # s ≡ segment(s)
pat = a + s
```

A variable's `symtype` *is* its type constraint: `slot(a::Real)` built
from an `a` of `symtype <: Real` only binds `Real`-typed subjects.
The same `Sym` used in two marker occurrences is *the same variable* —
see [non-linear patterns](#non-linear-patterns).

## The `vars` table

Predicates, bounds, and defaults live outside the expression, in the
`vars` map passed to `compile_pattern` — patterns stay readable and
specs stay swappable:

```@example guide
vars = Dict(
    a => slotspec(p -> p > 0),
    s => segmentspec(SymbolicUtils.issym; min = 1),
    c => slotspec(default = 5),
)
m = compile_pattern(a + s + optional(c); vars)
```

**`slotspec(predicate = nothing; default = nothing)`**

- `predicate` — `f(e) -> Bool` applied to the candidate before binding.
- `default` — the value bound by an `optional` position when the slot
  isn't consumed; non-symbolic values are `Const`-wrapped
  automatically, and a `param` marker term resolves its live `params`
  value when the default branch is taken (see
  [Runtime parameters](#runtime-parameters)).

**`segmentspec(predicate = nothing, sequence_predicate = nothing; min = 0, max = typemax(Int))`**

- `predicate` — `f(e) -> Bool` applied to *each* captured element.
- `sequence_predicate` — `f(vec) -> Bool` applied to the complete
  capture; sees the whole collection at once.
- `min`/`max` — capture-length bounds.

The two predicates have different pruning power. Under an **ordered**
head the capture is a contiguous run: if `predicate` rejects element
`i`, every run including `i` fails, so the run stops growing there —
`predicate` is a hard prune and `sequence_predicate` only invalidates
the current length (matching retries longer runs). Under an
**unordered** head the capture is a sub-multiset: a `predicate`-failing
element rejects only the combinations that contain it — other
selections still bind.

## Operation traits

A pattern head's behavior is declared with
`set_operation_traits(headsym; commutative, associative, identity)`;
the builtins `+` and `*` are already AC with identities `0`/`1`:

```@example guide
f = Sym{SymReal}(:f; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
g = Sym{SymReal}(:g; type = FnType{Tuple{Vararg{Number}}, Number, Nothing})
g = set_operation_traits(g; commutative = true)
f = set_operation_traits(f; associative = true, commutative = true,
                           identity = :f0)      # f() ≡ :f0
```

- **Associative**: nested same-head calls flatten —
  `f(p, f(q, r))` has the arg view `[p, q, r]`. Additionally, a
  non-`f` subject (or a zero-arg `f` subject) coerces to the
  one-argument view `[subject]` whenever `f` declares an `identity` —
  so `x + segment(s)` matches `x` with `s ↦ 0`.
- **Commutative**: positions dispatch over any unused subject arg;
  segments capture *sub-multisets* rather than contiguous runs.
- Both together give AC matching (the `+`/`*` behavior).

## Matching semantics

**Ordered heads** (free or associative-only) match children
positionally; `segment` captures contiguous runs, `optional` positions
try to consume the next arg first and enumerate the default second.

**Unordered heads** (commutative or AC) assign non-segment positions
to distinct subject args; `segment` positions take sub-multisets of
the leftover pool; `optional` positions try any leftover arg first,
then the default.

**Segments under `+`/`*` and declared identities.** An empty capture
materializes as the head's identity: `x + segment(s)` on `x` binds
`s ↦ 0`, `f(...)` on `f()` binds `s ↦ f0` for `identity = :f0`. An
empty capture under a generic head with no identity materializes as
the zero-arg term `f()`. A *single-element* capture materializes as
the element itself (`+(x) ≡ x`); `segment` values are otherwise the
head applied to the captures — `s ↦ f(p, q)`.

**Numeric constants under `+`/`*`.** Subject arguments are atomic —
a `Const` is one argument and is never split. The practical
consequence: `x + slot(n)` on `x - 2` matches with `n ↦ -2` (the
slot absorbs the signed constant), but `x - slot(n)` does **not**
match — the pattern contains `Mul(-1, slot(n))`, which cannot match
`Const(-2)` because there is no sign/coefficient splitting (SymPy's
matcher does split — `x - n` there yields `n ↦ 2`). Similarly
`x + slot(n)` on bare `x` fails: the engine does not bind implicit
identity elements (`n ↦ 0`) for missing terms. Write `x + slot(n)`
for "a constant term" and expect the signed value; capturing the
positive constant from a subtraction needs the splitting work tracked
in `TODO.md`.

**`optional` positions** are only legal under associative or AC heads
(the head must be able to "grow" an argument list to accommodate the
slot being present or absent) and the variable must have a `default`
in `vars` — both checked at `compile_pattern` time.

## Non-linear patterns

The same variable `Sym` in two or more marker occurrences binds once
and is rechecked by `isequal` at subsequent occurrences:

```@example guide
matchall(compile_pattern(f(slot(u), slot(u))), f(p, p))  # u ↦ p
matchall(compile_pattern(f(slot(u), slot(u))), f(p, q))  # []
matchall(compile_pattern(f(segment(v), segment(v))), f(x, x, y, y))
```

A bound *segment* rechecks its captured run elementwise — under
unordered heads the run must appear as a sub-multiset of the
remaining pool, in pool order.

## Head slots

A slot can match the *operation* itself: `slot(hd)(slot(a))` binds
`hd` to the subject's operation and `a` to its single argument —
`slot(hd)(slot(a))` on `sin(x)` gives `hd ↦ sin, a ↦ x`. Bound head
variables carry their traits: a `slot(hd)(...)` binding `+` is
treated as an AC head for that match.

## Constraints

`Constraint(fn, vars)` registers a cross-variable check: `fn` is
called with the bound values in `vars` order and must return `Bool`.
Constraints fire *as soon as* every listed variable is bound —
pruning partial assignments before deeper positions dispatch:

```@example guide
cn = Constraint(v -> !isequal(v[1], v[2]), [a, s])
matchall(pat, p + q; constraints = [cn])
```

`vars` may also hold `param` marker terms — they contribute their
live `params` value to the call without waiting on a binding, so a
constraint over only `param`s fires on every produced alternative
like a global one.

## Runtime parameters

A `param(x)` marker is a literal whose value lives *outside* the
compiled pattern, in a `params` table
(`Dict{Symbol, BasicSymbolic{SymReal}}`) keyed by the wrapped sym's
name. It binds nothing — it matches exactly the table's value, so one
compiled pattern serves every instantiation of the parameter:

```@example guide
pm = compile_pattern(param(t) * slot(p))
match(pm, x * y; params = Dict(:t => x))    # t resolves to x: p ↦ y
match(pm, z * y; params = Dict(:t => x))    # nothing — z ≠ x
```

Every query entry point takes `params`; a `RuleWorkspace` holds a
table that [`set_params!`](@ref) swaps between passes — engines pick
up the new values at the next site. `param` terms in the rhs splice
the resolved value, so the same compiled rule works before and after
a rebind:

```@example guide
using MatchMaker: RuleSet   # SymbolicUtils exports a different RuleSet

rs = RuleSet(CompiledRule[
    mmrule(param(t) * slot(p) + param(t) * slot(q) =>
           param(t) * (slot(p) + slot(q))),
])
ws = RuleWorkspace(rs; params = Dict(:t => y))
ws(y * x + y * z)          # factors the y-terms: y*(x + z)
set_params!(ws, Dict(:t => z))
ws(z * x + z * p)          # same rule — the z-terms now
```

An *unset* param is a usage error — `ArgumentError`, not a match
failure. A `Dict{Symbol, BasicSymbolic{SymReal}}` table is held
**live** — mutations are observed at the next site; other
dictionaries are converted once. Mutating a live table while a
search is suspended (inside an `eachmatch` callback, a callable rhs,
or between `iterate` steps of a match iterator) is undefined
behavior.

`param` markers are valid anywhere a marker can appear:

- **pattern positions** — `f(param(t), slot(a))` matches only the
  table's value in that argument slot.
- **the call head** — `term(param(f), …)` resolves the operation at
  match time; the resolved op's traits pick the match semantics, so
  `param(op)` bound to `+`, a free op, or a custom-traited op gives
  AC, positional, or custom behavior in one pattern.
- **rule rhs templates** — `lhs => param(t) + slot(a)` splices the
  value; a callable rhs reads the table through
  [`getparam`](@ref)`(view, :t)`.
- **`Constraint` `vars`** — see above.
- **`slotspec` defaults** — `slotspec(default = param(t))` resolves
  lazily, only when the `optional` position takes its default
  branch.
- **`instantiate`** — `instantiate(template, subst; params)` splices
  params into the rebuilt term (see [Instantiation](#instantiation)).

## Querying

| API | Result |
|---|---|
| `match(m, s)` | first `MarkersMap` or `nothing` |
| `matches(m, s)` | lazy iterator of `MarkersMap` |
| `matchall(m, s)` | `collect(matches(...))` |
| `boundmatches(m, s)` | lazy iterator of `BoundMatch` |
| `boundmatchall(m, s)` | `collect(boundmatches(...))` |
| `eachmatch(f, m, s)` | zero-materialization callback; stops when `f` returns `false` |
| `instantiate(rhs, subst)` | substitute bindings into a template |

All query entry points accept a pattern expression *or* a compiled
`Matcher` (compile once, match many), plus the kwargs
`constraints = Constraint[]`, `params` (the [`param`](@ref) table), and
`maxsteps = typemax(Int)` — a hard
budget on total engine steps; the iterator simply ends early when it
runs out, yielding a truncated result set.

### Result shapes and throughput

There are three result types, cheapest to most expensive per match:

- **`SubstitutionView`** (`eachmatch` callback argument) — a live,
  read-only view of the engine's binding state, valid only inside the
  callback. Zero per-result allocation; nothing is reconstructed.
  This is the high-throughput path — use it when the consumer folds
  results into a count/aggregate or exits early.
- **`BoundMatch`** (`boundmatches`/`boundmatchall`) — a *persistent*
  snapshot of the engine's index-only bindings plus the subject IR.
  Variable values resolve on access through the same materialization
  path (segment terms are reconstructed per read and *not* memoized).
  Roughly 10× cheaper than `matchall` on enumeration-heavy workloads;
  use it when collecting many results whose values are inspected
  sparsely — counting, comparing, or reading a few bound vars.
- **`MarkersMap`** (`match`/`matches`/`matchall`) — the fully eager
  result: a plain `Dict` of var → already-constructed `BasicSymbolic`,
  including `f(captured…)` reconstruction for every segment variable.
  The right default when every bound value will be used.

`materialize` converts a `SubstitutionView` or `BoundMatch` into a
persistent `MarkersMap`; materializing every variable of a `BoundMatch`
costs about the same as `matchall` would have.

Enumeration is **deterministic**: positions dispatch left-to-right
over raw `arguments` order, and distinct assignments produce distinct
result entries — so `matchall` may contain identical binding maps
when two assignments bind the same values (MatchPy semantics).

## Instantiation

`instantiate(rhs, subst)` substitutes bindings into a template
expression, splicing segment captures into `segment` positions:

```@example guide
instantiate(slot(u) + segment(v), Dict(u => x, v => p + q))   # x + p + q
```

- a `segment` position splices its captured args into the parent call;
  an identity-valued capture (e.g. `s ↦ 0` under `+`) splices nothing.
- a *single-element* capture materializes as one arg (`s ↦ p` splices
  `p`), never dropped — including non-identity `Const`s.
- head-slot binds (`hd ↦ +`) materialize as the bound operation.
- `param` markers in the template splice from a `params` table passed
  as a kwarg — `instantiate(param(t) + slot(u), subst; params)`; an
  unset param is an `ArgumentError`.

## The normalization caveat

Patterns are normalized by the algebra at **construction** time, before
the matcher sees them:

```@example guide
slot(x) * slot(x)   # ≡ slot(x)^2      — one pow node, not two slots
slot(x) + slot(x)   # ≡ 2 * slot(x)    — coefficient, not two slots
```

This matches Mathematica semantics (`x_ * x_` ≡ `x_^2`) and is correct,
but non-obvious: a "repeated slot" inside the same `+`/`*` collapses
before matching. Similarly `p * slot(a)` is a `Mul` whose pattern
children are the coefficient `p` and `slot(a)`, and subject `Mul`s
canonicalize the same way — which is why coefficient-splitting behaves
predictably under `*`. Literal matching of un-normalized trees is out
of scope (it would need a `TreeReal` pattern domain).

## Complexity notes

General AC matching is **NP-complete** — bipartite-assignment
enumeration can blow up exponentially in pathological cases. With
*linear* patterns (each variable occurs at most once) it is polynomial —
`O(|p|·|s|³)`, where `|p|` is the number of pattern positions and `|s|`
the number of subject arguments under the AC head — and the engine
front-loads candidate rejection (fail-fast before dispatch) so linear
patterns are fast in practice. `maxsteps` bounds the search when a
pattern/subject pair would otherwise enumerate forever — the result is a
truncated prefix of the deterministic enumeration, not an error.

Matching is otherwise linear-in-`matchall`-output in the same way as
MatchPy: sequence captures and unordered assignment are the dominant
costs; `eachmatch` over a compiled `Matcher` is the zero-allocation
iteration path.
