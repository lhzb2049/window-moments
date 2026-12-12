# Finite window-moment identities (Lean 4)

Small, self-contained lemmas about the family of sliding-window sums

```
S_t = ∑_{n ∈ (t, t+H]} a n ,        t ∈ [X, 2X) ,        a : ℕ → ℝ ,
```

and about the covering counts that appear when the sum over `t` is exchanged with the
sum over `n`:

| name | statement |
|---|---|
| `winSum` | the definition of `S_t` |
| `Vc_identity` | `∑_t (S_t − H)² = ∑_t S_t² − 2H ∑_t S_t + X·H²` |
| `coverCount` | `card {t ∈ [X,2X) : n ∈ (t, t+H]}` |
| `sum_winSum_swap` | `∑_t S_t = ∑_n a n · coverCount n` |
| `coverCount2` | `card {t ∈ [X,2X) : n ∈ (t,t+H] ∧ m ∈ (t,t+H]}` |
| `coverCount2_set` | that set is `Ico (max X (max n m − H)) (min (2X) (min n m))` |
| `coverCount2_eq` | hence `coverCount2 n m = card` of that interval |
| `coverCount2_le` | `coverCount2 n m ≤ H − (max n m − min n m)` for `H ≤ X` |
| `sum_sq_eq_coverCount2` | `∑_t S_t² = ∑_{n,m} a n · a m · coverCount2 n m` |
| `sum_sq_le_weighted` | `∑_t S_t² ≤ ∑_{n,m} a n · a m · (H − |n − m|)` for `a ≥ 0`, `H ≤ X` |
| `triangle_weight` | `H − d` is the number of `h < H` with `d ≤ h` (the first step of regrouping the triangle as a sum over shifts) |

`triangle_weight` is the pointwise identity that rewrites the triangular weight as a
count of shifts; summing it over the pair `(n,m)` and exchanging the order of summation
is what produces the usual `H·T₀ + 2∑_{h<H}(H−h)·T_h` form, where
`T_h = ∑_n a n · a (n+h)` is the shifted correlation of `a`.

`big` is the set `[X+1, 2X−1+H]` of points that some window covers.

## Why these

They are the finite, combinatorial core of a window-moment (large-sieve) argument:
the second moment of the window sums is rewritten as a weighted double sum whose
weights are the triangular numbers `H − |n − m|`.  `coverCount2_le` is the step that
produces the triangle, and it is where the hypothesis `H ≤ X` (and `1 ≤ X`) is
actually needed — without them the `n − 1` in the interval endpoints saturates in `ℕ`
and the bound fails.

Nothing here is specific to number theory: `a` is an arbitrary real sequence.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.36.0`, Mathlib pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lakefile.toml`).

Every lemma was checked against that exact pair; the file has no unfinished proof.

## Provenance

Extracted from an internal working document (the "Gate A" note of a window-majority
calculation) where these identities were needed to bound a centred second moment.
They are published here because they are reusable and self-contained, not because
they are tied to that application.

## Licence

MIT.
