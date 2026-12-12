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
| `triangle_weight` | `H − d` is the number of `h < H` with `d ≤ h` |
| `diag_weight` | the diagonal of the weighted double sum is `H · ∑_n (a n)²` |
| `sym2_split` | a symmetric double sum is the diagonal plus twice the upper triangle |
| `shift_ite` | pointwise: `∑_{1≤k≤H−1} [m = n+k]·(H−k) = [n<m]·(H−(m−n))` |
| `shift_reindex` | reindex the upper triangle by the lag `k = m − n` |
| `weighted_eq_shifted` | `∑_{n,m} a n a m (H − |n−m|) = H·T₀ + 2∑_{1≤k≤H−1}(H−k)·T_k` |
| `sum_sq_le_shifted` | **the final form**: `∑_t S_t² ≤ H·T₀ + 2∑_{1≤k≤H−1}(H−k)·T_k` |
| `corr` | the lag-`k` correlation `T_k = ∑_{n ∈ big, n+k ∈ big} a n · a (n+k)` |
| `weightCorr` | the triangular-weighted band `∑_{k=1}^{K} (H−k)·T_k` |
| `sum_Icc_split` | split an `Icc` sum at `c`: `∑_{k∈[a,b]} = ∑_{k∈[a,c]} + ∑_{k∈[c+1,b]}` |
| `small_lags_bound` | an 8x sieve bound plus `112·c·K ≤ H` gives `weightCorr ≤ X·H²/112` |
| `small_lags_bound_1120` | sharper: `1120·c·K ≤ H` gives `weightCorr ≤ X·H²/1120` |
| `LargeLagsBound` | **the open Hardy–Littlewood-type input** (a `Prop`, not proved): the large-lag band is `≤ 51/100 · X·H²` |
| `second_moment_of_lag_bounds` | `∑_t S_t² ≤ 17/16 · X·H²` from the diagonal and the two lag bands |
| `centred_moment_of_mean_bound` | `∑_t (S_t − H)² ≤ 1/8 · X·H²` from a first-moment deviation and the second moment |

With `T_k = ∑_{n ∈ [X+1, 2X−1+H]} a n · a (n+k)` restricted to the window union, the last
two lines are the usual regrouping of the triangular weight into shift correlations:
`sym2_split` separates the diagonal from the two triangles, `shift_reindex` reindexes the
upper triangle by the lag `k = m − n` (the terms with `k ≥ H` carry weight `0`, so
truncating at `H − 1` loses nothing), and the lower triangle is absorbed by symmetry.

`triangle_weight` records the same triangular weight from the other direction, as a count
of shifts `h < H` with `|n − m| ≤ h`; it is proved here for reuse but the regrouping above
takes the indicator route, which needs no further exchange of sums.

`big` is the set `[X+1, 2X−1+H]` of points that some window covers.

## Gate B: the corrected decomposition

The last block assembles the moments.  Writing `T_k` for the lag-`k` correlation and
`H·T₀` for the diagonal, `sum_sq_le_shifted` says

```
∑_t S_t²  ≤  H·T₀ + 2·∑_{1≤k≤H−1} (H−k)·T_k ,
```

and splitting the lag band at `K` (`sum_Icc_split`) gives

```
∑_t S_t²  ≤  diag + 2·(small band) + 2·(large band) .
```

The credits used are `diag ≤ 1/100`, `small ≤ 1/1120`, `large ≤ 51/100` (all relative to
`X·H²`); since `1/100 + 2/1120 + 2·51/100 = 1.0318… ≤ 17/16`, this yields
`∑_t S_t² ≤ 17/16·X·H²`, and with a first-moment deviation `|∑_t S_t − X·H| ≤ X·H/32`
the `Vc_identity` turns it into `∑_t (S_t − H)² ≤ 1/8·X·H²`.  The `1/8` is exactly the
`1/16` second-moment excess plus the `1/16` that the mean deviation contributes.

The one input that is **not** proved here is the large-lag estimate `LargeLagsBound`
— a Hardy–Littlewood type weighted pair-correlation bound.  It appears as a named
`Prop` and enters as an explicit hypothesis of `second_moment_of_lag_bounds`; no axiom
is introduced, and every declaration in the file is proved.

Two constants were corrected after counterexamples:

* the first-moment deviation must be measured on the scale `X·H` (the scale of
  `∑_t S_t`), not `X·H²` — with the `X·H²` scale the implication fails
  (`X = 2`, `H = 16`, `a 3 = −16`, `a 19 = 16` satisfies both bounds and gives
  `∑_t (S_t − H)² = 1024` against the claimed `64`);
* the credits must add up: `diag + 2·small + 2·large ≤ 17/16`.  The earlier
  `1/2 + 2/112 + 2·53/100 = 2209/1400` exceeds `17/16`, and indeed fails for the
  constant sequence `a n = M` with `M² = 1.07`, `X = 5·10⁷`, `H = 500`, `K = 4`
  (all three hypotheses hold, while `∑_t S_t² = 1.07·X·H² > 17/16·X·H²`).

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
they are tied to that application.  The Gate B assembly at the end carries the same
provenance; its only unfinished piece is the analytic input `LargeLagsBound`, which is
kept as an explicit hypothesis rather than as an axiom.

## Licence

MIT.
