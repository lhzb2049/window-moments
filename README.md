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
| `LargeLagsBound` | **the open Hardy–Littlewood-type input on the large-lag band** (a `Prop`, not proved): `∑_{K<k<H}(H−k)·T_k ≤ 51/100 · X·H²` |
| `TotalCorrBound` | **the open input in total form** (a `Prop`, not proved; stronger): `∑_{1≤k≤H−1}(H−k)·T_k ≤ 51/100 · X·H²` |
| `corr_eq_inner` | the inner sum of `sum_sq_le_shifted` *is* `corr` (definitional) |
| `corr_nonneg` | `a ≥ 0 ⇒ T_k ≥ 0` |
| `sum_Icc_split` | split an `Icc` sum at `c`: `∑_{k∈[a,b]} = ∑_{k∈[a,c]} + ∑_{k∈[c+1,b]}` |
| `small_lags_bound` | a per-lag sieve bound plus `112·c·K ≤ H` gives `weightCorr ≤ X·H²/112` |
| `small_lags_bound_1120` | sharper: `1120·c·K ≤ H` gives `weightCorr ≤ X·H²/1120` |
| `large_lags_bound` | `TotalCorrBound ⇒ LargeLagsBound` (the former open lemma, now a proved bridge) |
| `second_moment_of_lag_bounds` | `∑_t S_t² ≤ 17/16·X·H²` from the two lag bands and the diagonal (`69/2800`) |
| `second_moment_of_lag_bounds_total` | the same bound from the total input and the diagonal (`17/400`) |
| `second_moment_of_lag_bounds_split` | the tightened two-band assembly (`1/1120` small band, `57/1400` diagonal) |
| `centred_moment_of_sq_bound` | strict mean `∑_t S_t = X·H` ⇒ `∑_t (S_t − H)² ≤ X·H²/16` |
| `centred_moment_of_mean_bound` | mean deviation `≤ X·H/32` ⇒ `∑_t (S_t − H)² ≤ 1/8·X·H²` |

With `T_k = ∑_{n ∈ [X+1, 2X−1+H]} a n · a (n+k)` restricted to the window union, the last
two lines are the usual regrouping of the triangular weight into shift correlations:
`sym2_split` separates the diagonal from the two triangles, `shift_reindex` reindexes the
upper triangle by the lag `k = m − n` (the terms with `k ≥ H` carry weight `0`, so
truncating at `H − 1` loses nothing), and the lower triangle is absorbed by symmetry.

`triangle_weight` records the same triangular weight from the other direction, as a count
of shifts `h < H` with `|n − m| ≤ h`; it is proved here for reuse but the regrouping above
takes the indicator route, which needs no further exchange of sums.

`big` is the set `[X+1, 2X−1+H]` of points that some window covers.

## Gate B: the decomposition and its one open input

`sum_sq_le_shifted` gives `∑_t S_t² ≤ H·T₀ + 2·∑_{1≤k≤H−1}(H−k)·T_k`, that is

```
∑_t S_t²  ≤  diag + 2·(small band k ≤ K) + 2·(large band K < k < H) .
```

All the constants in the file are proved, and the `Budget` examples check the arithmetic.
With `diag ≤ 69/2800`, `small ≤ 1/112` and `large ≤ 51/100` the credits sum to `17/16`;
shrinking the small band to `1/1120` raises the diagonal credit to `57/1400`; and the
"total" form of the analytic input bounds the whole triangle by `51/100`, leaving `17/400`
for the diagonal:

| assembly | small band | large band | diagonal | budget identity |
|---|---|---|---|---|
| `second_moment_of_lag_bounds` | `1/112` | `51/100` | `69/2800` | `2(1/112+51/100)+69/2800 = 17/16` |
| `second_moment_of_lag_bounds_split` | `1/1120` | `51/100` | `57/1400` | `2(1/1120+51/100)+57/1400 = 17/16` |
| `second_moment_of_lag_bounds_total` | — | total `51/100` | `17/400` | `2(51/100)+17/400 = 17/16` |

`centred_moment_of_sq_bound` then gives `∑_t (S_t − H)² ≤ X·H²/16` under the strict mean
`∑_t S_t = X·H`, while `centred_moment_of_mean_bound` gives `1/8·X·H²` under the mean
deviation `|∑_t S_t − X·H| ≤ X·H/32`; the `1/8` is exactly `1/16` (second-moment excess)
plus `1/16` (mean deviation), and it is sharp.

The one input that is **not** proved here is the Hardy–Littlewood type weighted
pair-correlation bound.  It appears in two named forms, `LargeLagsBound` (large-lag band)
and `TotalCorrBound` (the whole band, stronger, and what the main chain uses);
`large_lags_bound` proves that the total form implies the large-lag form, using only
`corr_nonneg`.  Both are `def ... : Prop`: no axiom is introduced, and every declaration
in the file is proved.  For `a` supported on primes with weight `log p − 1` this input is
a Hardy–Littlewood type asymptotic — a conjecture in the relevant range — and it is
isolated here by design.

### Two constants corrected after counterexamples

* the first-moment deviation is measured on the scale `X·H` (the scale of `∑_t S_t`),
  not `X·H²`: with the `X·H²` scale the implication fails (`X = 2`, `H = 16`,
  `a 3 = −16`, `a 19 = 16` satisfies both bounds and gives `∑_t (S_t − H)² = 1024`
  against the claimed `64`);
* the credits must add up to at most `17/16`: the earlier
  `1/2 + 2/112 + 2·53/100 = 2209/1400` exceeds it, and indeed fails for the constant
  sequence `a n = M` with `M² = 1.07`, `X = 5·10⁷`, `H = 500`, `K = 4`
  (all hypotheses hold, while `∑_t S_t² = 1.07·X·H² > 17/16·X·H²`).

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
provenance; its only unfinished piece is the analytic input (`TotalCorrBound`, and its
implied `LargeLagsBound`), which is kept as an explicit hypothesis rather than as an
axiom.

## Licence

MIT.
