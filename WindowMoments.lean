/-
Finite window-moment identities for sums over sliding windows.

For `a : ℕ → ℝ`, `S_t = ∑_{n ∈ (t, t+H]} a n`, with `t` running over `[X, 2X)`,
these lemmas compute the first and second moments of the family `S_t` in two ways:

* algebraically (`Vc_identity`);
* by exchanging the order of summation (`sum_winSum_swap`, `sum_sq_eq_coverCount2`),
  which turns a sum over windows into a weighted sum over the tape, the weights being
  the number of windows covering a point (`coverCount`, `coverCount2`).

`coverCount2_le` bounds the pair coverage by `H - |n - m|`, which yields the weighted
bound `sum_sq_le_weighted` used in the large-sieve step of a window-moment argument.

Every lemma was checked with Lean 4 and the Mathlib revision pinned in
`lean-toolchain`; no proof is left unfinished.
-/
import Mathlib

set_option maxHeartbeats 1600000

namespace WindowMoments

/-
Gate A · 第 3 步：二阶覆盖计数 c(n,m) 的闭式与三角权上界

   c(n,m) = card {t ∈ [X,2X) : t < min(n,m) ∧ max(n,m) ≤ t+H}
          = card (Ico (max X (max n m − H)) (min (2X) (min n m)))
   ⇒ c ≤ H − (max n m − min n m)      （当 1 ≤ X 且 H ≤ X）

关键（agent-GateA.md §7 已警告）：`1 ≤ X` 不可省——否则 n=0 时 n−1 饱和，
`t < n` 推不出。omega 对 Nat 减法饱和无能为力，需显式 hX + by_cases 分支。
-/



/-- 两个窗口 (t, t+H] 同时覆盖 n,m 的 t 的个数。 -/
noncomputable def coverCount2 (X H n m : ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter
    (fun t => n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H))).card

/-- Nat 减法饱和的移除：a − b ≤ t 且 b ≤ a ⇒ a ≤ t + b。 -/
private lemma sub_le_of_sub_le {a b t : ℕ} (h : a - b ≤ t) : a ≤ t + b :=
  Nat.sub_le_iff_le_add.mp h

/-- 集合恒等式：上界写成 min (2X) a，避免 −1/+1 的饱和坑。 -/
theorem coverCount2_set (X H n m : ℕ) (hX : 1 ≤ X) :
    (Finset.Ico X (2 * X)).filter
        (fun t => n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H))
      = Finset.Ico (max X (max n m - H)) (min (2 * X) (min n m)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨htX, ht2X⟩, ⟨htn, hntH⟩, ⟨htm, hmtH⟩⟩
    constructor
    · exact max_le htX (by omega)
    · exact lt_min ht2X (lt_min htn htm)
  · rintro ⟨htlo, hthi⟩
    have htX' : X ≤ t := le_trans (le_max_left _ _) htlo
    have hmaxH : max n m - H ≤ t := le_trans (le_max_right _ _) htlo
    have ht2X' : t < 2 * X := lt_of_lt_of_le hthi (min_le_left _ _)
    have htmin' : t < min n m := lt_of_lt_of_le hthi (min_le_right _ _)
    have htn' : t < n := lt_of_lt_of_le htmin' (min_le_left _ _)
    have htm' : t < m := lt_of_lt_of_le htmin' (min_le_right _ _)
    have hn_le : n ≤ t + H := by
      by_cases hnH : H ≤ n
      · have hsub : n - H ≤ max n m - H := Nat.sub_le_sub_right (le_max_left n m) H
        exact sub_le_of_sub_le (le_trans hsub hmaxH)
      · have hnltH : n < H := Nat.lt_of_not_ge hnH
        omega
    have hm_le : m ≤ t + H := by
      by_cases hmH : H ≤ m
      · have hsub : m - H ≤ max n m - H := Nat.sub_le_sub_right (le_max_right n m) H
        exact sub_le_of_sub_le (le_trans hsub hmaxH)
      · have hmltH : m < H := Nat.lt_of_not_ge hmH
        omega
    exact ⟨⟨htX', ht2X'⟩, ⟨htn', hn_le⟩, ⟨htm', hm_le⟩⟩

/-- 闭式。 -/
theorem coverCount2_eq (X H n m : ℕ) (hX : 1 ≤ X) :
    coverCount2 X H n m =
      (Finset.Ico (max X (max n m - H)) (min (2 * X) (min n m))).card := by
  unfold coverCount2
  rw [coverCount2_set X H n m hX]

/-- 上界：1 ≤ X 且 H ≤ X ⇒ coverCount2 ≤ H − |n−m|。 -/
theorem coverCount2_le (X H n m : ℕ) (hX : 1 ≤ X) (hH : H ≤ X) :
    coverCount2 X H n m ≤ H - (max n m - min n m) := by
  rw [coverCount2_eq X H n m hX, Nat.card_Ico]
  by_cases hbig : n ≤ m
  · have hmx : max n m = m := max_eq_right hbig
    have hmn' : min n m = n := min_eq_left hbig
    rw [hmx, hmn']
    by_cases hmH : H ≤ m
    · have hle : m - H ≤ max X (m - H) := le_max_right _ _
      omega
    · have hmltH : m < H := Nat.lt_of_not_ge hmH
      omega
  · have hnm' : m ≤ n := le_of_not_ge hbig
    have hmx : max n m = n := max_eq_left hnm'
    have hmn' : min n m = m := min_eq_right hnm'
    rw [hmx, hmn']
    by_cases hnH : H ≤ n
    · have hle : n - H ≤ max X (n - H) := le_max_right _ _
      omega
    · have hnltH : n < H := Nat.lt_of_not_ge hnH
      omega

/-!
Gate A · 第 4 步重写（指标函数路线）：`∑_t S_t² = ∑_{n,m} a n · a m · coverCount2 X H n m`

思路（probeC 建议）：所有换序都在**固定 Finset** `big` 上做，用 `if` 指示函数吸收
"n 在窗口里"这一条件，避免 `Finset.sum_comm'` 的依赖集形态。
-/




noncomputable def winSum (a : ℕ → ℝ) (H t : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc t (t + H), a n

/-- 所有窗口的并：`t ∈ [X,2X)`、`n ∈ (t,t+H]` ⇒ `n ∈ [X+1, 2X−1+H]`。 -/
def big (X H : ℕ) : Finset ℕ := Finset.Icc (X + 1) (2 * X - 1 + H)

lemma Ioc_subset_big {X H t : ℕ} (ht : t ∈ Finset.Ico X (2 * X)) :
    Finset.Ioc t (t + H) ⊆ big X H := by
  intro n hn
  rw [Finset.mem_Ioc] at hn
  rw [Finset.mem_Ico] at ht
  simp only [big, Finset.mem_Icc]
  constructor <;> omega

/-- 窗口和写成 `big` 上的指标和。 -/
lemma winSum_eq_indicator (a : ℕ → ℝ) {X H t : ℕ} (ht : t ∈ Finset.Ico X (2 * X)) :
    winSum a H t
      = ∑ n ∈ big X H, (if n ∈ Finset.Ioc t (t + H) then a n else 0) := by
  rw [winSum]
  calc ∑ n ∈ Finset.Ioc t (t + H), a n
      = ∑ n ∈ Finset.Ioc t (t + H),
          (if n ∈ Finset.Ioc t (t + H) then a n else 0) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [if_pos hn]
    _ = ∑ n ∈ big X H, (if n ∈ Finset.Ioc t (t + H) then a n else 0) := by
          refine Finset.sum_subset (Ioc_subset_big ht) ?_
          intro n _ hn
          rw [if_neg hn]

/-- 平方展开成 `big × big` 上的双重指标和。 -/
lemma winSum_sq_eq (a : ℕ → ℝ) {X H t : ℕ} (ht : t ∈ Finset.Ico X (2 * X)) :
    (winSum a H t) ^ 2
      = ∑ n ∈ big X H, ∑ m ∈ big X H,
          (if n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H) then a n * a m else 0) := by
  rw [pow_two, winSum_eq_indicator a ht, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases h1 : n ∈ Finset.Ioc t (t + H) <;>
    by_cases h2 : m ∈ Finset.Ioc t (t + H) <;>
    simp [h1, h2]

/-- **第 4 步主引理**：平方和 = 加权覆盖计数（覆盖计数用 `filter` 的 card）。 -/
theorem sum_sq_eq_coverCount2 (a : ℕ → ℝ) (X H : ℕ) (hX : 1 ≤ X) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      = ∑ n ∈ big X H, ∑ m ∈ big X H,
          a n * a m * (coverCount2 X H n m : ℝ) := by
  classical
  calc ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      = ∑ t ∈ Finset.Ico X (2 * X), ∑ n ∈ big X H, ∑ m ∈ big X H,
          (if n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H)
            then a n * a m else 0) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          exact winSum_sq_eq a ht
    _ = ∑ n ∈ big X H, ∑ t ∈ Finset.Ico X (2 * X), ∑ m ∈ big X H,
          (if n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H)
            then a n * a m else 0) := Finset.sum_comm
    _ = ∑ n ∈ big X H, ∑ m ∈ big X H, ∑ t ∈ Finset.Ico X (2 * X),
          (if n ∈ Finset.Ioc t (t + H) ∧ m ∈ Finset.Ioc t (t + H)
            then a n * a m else 0) := by
          refine Finset.sum_congr rfl ?_
          intro n _
          rw [Finset.sum_comm]
    _ = ∑ n ∈ big X H, ∑ m ∈ big X H,
          a n * a m * (coverCount2 X H n m : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro n _
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul]
          rw [coverCount2]
          ring

/-- **Gate A 主上界**：`∑_t S_t² ≤ ∑_{n,m} a n a m · (H − |n−m|)`（`a ≥ 0`, `H ≤ X`）。 -/
theorem sum_sq_le_weighted (a : ℕ → ℝ) (X H : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ ∑ n ∈ big X H, ∑ m ∈ big X H,
          a n * a m * ((H - (max n m - min n m) : ℕ) : ℝ) := by
  classical
  rw [sum_sq_eq_coverCount2 a X H hX]
  refine Finset.sum_le_sum ?_
  intro n _
  refine Finset.sum_le_sum ?_
  intro m _
  have hnn : (0 : ℝ) ≤ a n * a m := mul_nonneg (ha n) (ha m)
  have hcc : (coverCount2 X H n m : ℝ) ≤ ((H - (max n m - min n m) : ℕ) : ℝ) := by
    exact_mod_cast coverCount2_le X H n m hX hH
  exact mul_le_mul_of_nonneg_left hcc hnn

/-- 覆盖次数：窗口 (t, t+H] 覆盖 n 的 t 的个数。 -/
noncomputable def coverCount (X H n : ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter (fun t => n ∈ Finset.Ioc t (t + H))).card

/-- 换序：∑_t winSum = ∑_{n ∈ [X+1, 2X-1+H]} a n × coverCount n。 -/
theorem sum_winSum_swap (a : ℕ → ℝ) (X H : ℕ) :
    ∑ t ∈ Finset.Ico X (2 * X), winSum a H t
      = ∑ n ∈ Finset.Icc (X + 1) (2 * X - 1 + H), a n * (coverCount X H n : ℝ) := by
  classical
  unfold winSum coverCount
  let s := Finset.Ico X (2 * X)
  let big := Finset.Icc (X + 1) (2 * X - 1 + H)
  have hmem : ∀ (t n : ℕ),
      t ∈ s ∧ n ∈ Finset.Ioc t (t + H) ↔
      t ∈ s.filter (fun t => n ∈ Finset.Ioc t (t + H)) ∧ n ∈ big := by
    intro t n
    constructor
    · rintro ⟨ht, hn⟩
      constructor
      · exact Finset.mem_filter.mpr ⟨ht, hn⟩
      · change n ∈ Finset.Icc (X + 1) (2 * X - 1 + H)
        rw [Finset.mem_Icc]
        change t ∈ Finset.Ico X (2 * X) at ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_Ioc] at hn
        constructor <;> omega
    · rintro ⟨htf, hnbig⟩
      simp only [Finset.mem_filter] at htf
      exact ⟨htf.1, htf.2⟩
  calc ∑ t ∈ s, ∑ n ∈ Finset.Ioc t (t + H), a n
      = ∑ n ∈ big, ∑ t ∈ s.filter (fun t => n ∈ Finset.Ioc t (t + H)), a n :=
        Finset.sum_comm' hmem
    _ = ∑ n ∈ big, a n * ((s.filter (fun t => n ∈ Finset.Ioc t (t + H))).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_const]
        simp [nsmul_eq_mul, mul_comm]

/-- (I0) 中心化二阶矩的纯代数展开：
`∑_t (S_t − H)² = ∑_t S_t² − 2H·∑_t S_t + X·H²`，
其中 `∑_t 1 = card (Ico X (2X)) = X`。 -/
theorem Vc_identity (a : ℕ → ℝ) (X H : ℕ) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t - (H : ℝ)) ^ 2
      = ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
        - 2 * (H : ℝ) * (∑ t ∈ Finset.Ico X (2 * X), winSum a H t)
        + (X : ℝ) * (H : ℝ) ^ 2 := by
  have hcard : (Finset.Ico X (2 * X)).card = X := by
    rw [Nat.card_Ico]
    omega
  have step : ∀ t ∈ Finset.Ico X (2 * X),
      (winSum a H t - (H : ℝ)) ^ 2
        = (winSum a H t) ^ 2 - 2 * (H : ℝ) * winSum a H t + (H : ℝ) ^ 2 := by
    intro t _
    ring
  calc ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t - (H : ℝ)) ^ 2
      = ∑ t ∈ Finset.Ico X (2 * X),
          ((winSum a H t) ^ 2 - 2 * (H : ℝ) * winSum a H t + (H : ℝ) ^ 2) :=
        Finset.sum_congr rfl step
    _ = (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2)
          - 2 * (H : ℝ) * (∑ t ∈ Finset.Ico X (2 * X), winSum a H t)
          + (X : ℝ) * (H : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard,
          ← Finset.mul_sum]
        simp [nsmul_eq_mul]

/-- The triangular weight as a count of shifts: `H - d` is the number of `h < H`
with `d ≤ h` (with the usual `ℕ` subtraction, saturating at `0`). -/
theorem triangle_weight (H d : ℕ) :
    ((H - d : ℕ) : ℝ) = ∑ h ∈ Finset.range H, (if d ≤ h then (1 : ℝ) else 0) := by
  induction H with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : d ≤ n
      · have hsub : n + 1 - d = (n - d) + 1 := Nat.succ_sub h
        rw [if_pos h, hsub]
        push_cast
        rw [ih]
      · have hn : n < d := Nat.lt_of_not_le h
        have hz : n + 1 - d = 0 := by omega
        rw [if_neg h, hz]
        have hzero : (∑ x ∈ Finset.range n, (if d ≤ x then (1 : ℝ) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_range] at hx
          rw [if_neg]
          omega
        rw [hzero]
        norm_num


/-! ## Regrouping into shift correlations

The diagonal carries the full weight `H` (`diag_weight`), splitting a symmetric double sum
into diagonal plus twice the upper triangle (`sym2_split`) and reindexing that triangle by
the lag `k = m - n` (`shift_reindex`) gives `weighted_eq_shifted`, and combined with the
already proved `sum_sq_le_weighted` this yields `sum_sq_le_shifted`.
-/

/-- The diagonal contributes the full weight `H`. -/
lemma diag_weight (a : ℕ → ℝ) (s : Finset ℕ) (H : ℕ) :
    ∑ n ∈ s, a n * a n * ((H : ℕ) : ℝ) = (H : ℝ) * ∑ n ∈ s, (a n) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

/-- A symmetric double sum is the diagonal plus twice the upper triangle. -/
lemma sym2_split (f : ℕ → ℕ → ℝ) (s : Finset ℕ)
    (hsym : ∀ n m, f n m = f m n) :
    ∑ n ∈ s, ∑ m ∈ s, f n m
      = (∑ n ∈ s, f n n)
        + 2 * ∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m), f n m := by
  classical
  have hsplit : ∀ n ∈ s, ∑ m ∈ s, f n m
      = (∑ m ∈ s, (if m < n then f n m else 0))
        + (∑ m ∈ s, (if m = n then f n m else 0))
        + (∑ m ∈ s, (if n < m then f n m else 0)) := by
    intro n _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    by_cases h1 : m < n
    · have h2 : ¬ (m = n) := by omega
      have h3 : ¬ (n < m) := by omega
      rw [if_pos h1, if_neg h2, if_neg h3]
      ring
    · by_cases h2 : m = n
      · subst h2
        simp
      · have h3 : n < m := by omega
        rw [if_neg h1, if_neg h2, if_pos h3]
        ring
  have hmid : (∑ n ∈ s, ∑ m ∈ s, (if m = n then f n m else 0)) = ∑ n ∈ s, f n n := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [Finset.sum_ite_eq' s n (fun m => f n m), if_pos hn]
  have hlow : (∑ n ∈ s, ∑ m ∈ s, (if m < n then f n m else 0))
      = ∑ n ∈ s, ∑ m ∈ s, (if n < m then f n m else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [hsym b a]
  have hC : (∑ n ∈ s, ∑ m ∈ s, (if n < m then f n m else 0))
      = ∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m), f n m := by
    refine Finset.sum_congr rfl ?_
    intro n _
    exact (Finset.sum_filter (s := s) (p := fun m => n < m) (f := fun m => f n m)).symm
  calc ∑ n ∈ s, ∑ m ∈ s, f n m
      = ∑ n ∈ s, ((∑ m ∈ s, (if m < n then f n m else 0))
            + (∑ m ∈ s, (if m = n then f n m else 0))
            + (∑ m ∈ s, (if n < m then f n m else 0))) := Finset.sum_congr rfl hsplit
    _ = (∑ n ∈ s, ∑ m ∈ s, (if m < n then f n m else 0))
          + (∑ n ∈ s, ∑ m ∈ s, (if m = n then f n m else 0))
          + (∑ n ∈ s, ∑ m ∈ s, (if n < m then f n m else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ n ∈ s, f n n) + 2 * ∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m), f n m := by
        rw [hlow, hC, hmid]
        ring

/-- Pointwise reindexing of a single pair by the lag `k = m - n` (the terms with
`k ≥ H` carry weight `0`, which is why `Icc 1 (H - 1)` loses nothing). -/
lemma shift_ite (a : ℕ → ℝ) (H n m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (H - 1),
        (if m = n + k then a n * a m * ((H - k : ℕ) : ℝ) else 0))
      = (if n < m then a n * a m * ((H - (m - n) : ℕ) : ℝ) else 0) := by
  by_cases hnm : n < m
  · rw [if_pos hnm]
    by_cases hk : m - n ≤ H - 1
    · have hk1 : 1 ≤ m - n := by omega
      have hkmem : m - n ∈ Finset.Icc 1 (H - 1) := Finset.mem_Icc.mpr ⟨hk1, hk⟩
      rw [Finset.sum_eq_single (m - n) ?_ (fun h => absurd hkmem h)]
      · rw [if_pos (by omega : m = n + (m - n))]
      · intro b hb hne
        rw [if_neg]
        intro h
        exact hne (by omega)
    · have hH : H ≤ m - n := by omega
      have hz : (H - (m - n) : ℕ) = 0 := by omega
      rw [hz]
      simp only [Nat.cast_zero, mul_zero]
      rw [Finset.sum_eq_zero]
      intro b hb
      rw [if_neg]
      intro h
      rw [Finset.mem_Icc] at hb
      omega
  · rw [if_neg hnm]
    rw [Finset.sum_eq_zero]
    intro b hb
    rw [if_neg]
    intro h
    rw [Finset.mem_Icc] at hb
    omega

/-- Reindex the upper triangle by the lag `k = m - n`. -/
lemma shift_reindex (a : ℕ → ℝ) (s : Finset ℕ) (H : ℕ) :
    ∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m),
        a n * a m * ((H - (m - n) : ℕ) : ℝ)
      = ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
          (∑ n ∈ s, a n * (if n + k ∈ s then a (n + k) else 0)) := by
  classical
  have hinner : ∀ n ∈ s,
      (∑ m ∈ s.filter (fun m => n < m), a n * a m * ((H - (m - n) : ℕ) : ℝ))
        = ∑ k ∈ Finset.Icc 1 (H - 1),
            ((H - k : ℕ) : ℝ) * (a n * (if n + k ∈ s then a (n + k) else 0)) := by
    intro n _
    calc (∑ m ∈ s.filter (fun m => n < m), a n * a m * ((H - (m - n) : ℕ) : ℝ))
        = ∑ m ∈ s, ∑ k ∈ Finset.Icc 1 (H - 1),
            (if m = n + k then a n * a m * ((H - k : ℕ) : ℝ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro m _
          exact (shift_ite a H n m).symm
      _ = ∑ k ∈ Finset.Icc 1 (H - 1), ∑ m ∈ s,
            (if m = n + k then a n * a m * ((H - k : ℕ) : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 (H - 1),
            ((H - k : ℕ) : ℝ) * (a n * (if n + k ∈ s then a (n + k) else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_ite_eq' s (n + k) (fun m => a n * a m * ((H - k : ℕ) : ℝ))]
          by_cases hk : n + k ∈ s
          · rw [if_pos hk, if_pos hk]
            ring
          · rw [if_neg hk, if_neg hk]
            ring
  calc ∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m), a n * a m * ((H - (m - n) : ℕ) : ℝ)
      = ∑ n ∈ s, ∑ k ∈ Finset.Icc 1 (H - 1),
            ((H - k : ℕ) : ℝ) * (a n * (if n + k ∈ s then a (n + k) else 0)) :=
        Finset.sum_congr rfl hinner
    _ = ∑ k ∈ Finset.Icc 1 (H - 1), ∑ n ∈ s,
            ((H - k : ℕ) : ℝ) * (a n * (if n + k ∈ s then a (n + k) else 0)) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
          (∑ n ∈ s, a n * (if n + k ∈ s then a (n + k) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.mul_sum]

/-- The weighted double sum equals the diagonal plus twice the shift correlations. -/
lemma weighted_eq_shifted (a : ℕ → ℝ) (s : Finset ℕ) (H : ℕ) :
    ∑ n ∈ s, ∑ m ∈ s, a n * a m * ((H - (max n m - min n m) : ℕ) : ℝ)
      = (H : ℝ) * (∑ n ∈ s, (a n) ^ 2)
        + 2 * ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
            (∑ n ∈ s, a n * (if n + k ∈ s then a (n + k) else 0)) := by
  classical
  have hsym : ∀ n m : ℕ,
      a n * a m * ((H - (max n m - min n m) : ℕ) : ℝ)
        = a m * a n * ((H - (max m n - min m n) : ℕ) : ℝ) := by
    intro n m
    rw [max_comm n m, min_comm n m, mul_comm (a n) (a m)]
  rw [sym2_split (fun n m => a n * a m * ((H - (max n m - min n m) : ℕ) : ℝ)) s hsym]
  have hdiag : (∑ n ∈ s, a n * a n * ((H - (max n n - min n n) : ℕ) : ℝ))
      = (H : ℝ) * ∑ n ∈ s, (a n) ^ 2 := by
    rw [← diag_weight a s H]
    refine Finset.sum_congr rfl ?_
    intro n _
    simp [max_self, min_self]
  have hupper : (∑ n ∈ s, ∑ m ∈ s.filter (fun m => n < m),
        a n * a m * ((H - (max n m - min n m) : ℕ) : ℝ))
      = ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
          (∑ n ∈ s, a n * (if n + k ∈ s then a (n + k) else 0)) := by
    rw [← shift_reindex a s H]
    refine Finset.sum_congr rfl ?_
    intro n _
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [Finset.mem_filter] at hm
    have hlt : n < m := hm.2
    rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
  rw [hdiag, hupper]

/-- The final form: window-moment bound in terms of shift correlations. -/
theorem sum_sq_le_shifted (a : ℕ → ℝ) (X H : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
            (∑ n ∈ big X H, a n * (if n + k ∈ big X H then a (n + k) else 0)) := by
  refine le_trans (sum_sq_le_weighted a X H hX hH ha) ?_
  exact le_of_eq (weighted_eq_shifted a (big X H) H)



/-! ## Gate B, corrected decomposition

Everything above is proved.  The statements below replace the previous (falsified)
stubs; see `README.md` for the counterexamples and the corrected constants.

Scales (`H ≤ X`, everything relative to `X·H²`):

* the triangular-weighted correlation `∑_k (H−k)·T_k` has main term ≈ `0.504·X·H²`;
* the small-lag band (`k ≤ K`, the 8x band of `PrimePairEight`) is credited `1/1120`
  (the 5.2% scenario of the analysis; the coarser `1/112` version is proved above);
* the diagonal is credited `1/100` and the large-lag band `51/100`, so that
  `1/100 + 2·(1/1120) + 2·(51/100) = 1.0318… ≤ 17/16` and the assembly closes;
* the Hardy–Littlewood input is therefore a *relative* accuracy requirement on the
  large-lag weighted correlation (`51/100` against a main term `≈ 0.504`), not an
  absolute credit.

Two corrections relative to the previous hand-off:

* the first-moment deviation bound is on the scale `X·H` — the scale of `∑_t S_t` —
  and not `X·H²`; with the old `X·H²` scale the statement is false (`X = 2`, `H = 16`,
  `a 3 = −16`, `a 19 = 16` satisfies the hypotheses and violates the conclusion);
* the three lag-band credits have to satisfy `hdiag + 2·hA + 2·hB ≤ 17/16`, otherwise
  the conclusion cannot follow from them: the old credits `1/2 + 2/112 + 2·53/100 =
  2209/1400` exceed `17/16` (and a constant-sequence counterexample exists).

The one genuinely open input is `LargeLagsBound` (Hardy–Littlewood type); it is kept
as a named proposition consumed as a hypothesis, so every declaration below is proved.
-/

/-- The lag-`k` correlation `T_k = ∑_{n ∈ big, n+k ∈ big} a n · a (n+k)`. -/
noncomputable def corr (a : ℕ → ℝ) (X H k : ℕ) : ℝ :=
  ∑ n ∈ big X H, a n * (if n + k ∈ big X H then a (n + k) else 0)

/-- The triangular-weighted sum `∑_{k=1}^{K} (H − k)·T_k`. -/
noncomputable def weightCorr (a : ℕ → ℝ) (X H K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k

/-- **The open Hardy–Littlewood-type input** (previously `large_lags_bound`): the
large-lag band `K < k < H` carries at most `51/100` of `X·H²`.  This is *not* proved
here — the analytic estimate has to supply it.  It enters the assembly below as the
explicit hypothesis `hB` of `second_moment_of_lag_bounds`, never as an axiom. -/
def LargeLagsBound (a : ℕ → ℝ) (X H K : ℕ) : Prop :=
  ∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
    ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2

/-- **TODO 1 (combinatorial, proved)**: split an `Icc` sum at `c`. -/
lemma sum_Icc_split (f : ℕ → ℝ) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k
      = ∑ k ∈ Finset.Icc a c, f k + ∑ k ∈ Finset.Icc (c + 1) b, f k := by
  classical
  have hdisj : Disjoint (Finset.Icc a c) (Finset.Icc (c + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext x
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

/-- **TODO 2 (proved with the sieve input)**: the small-lag band carries at most
`1/112` of `X·H²`.  `hsieve` is the per-lag bound supplied by `PrimePairEight`
(an 8x upper bound), `hKH` is the band-width condition `112·c·K ≤ H`. -/
lemma small_lags_bound (a : ℕ → ℝ) (X H K : ℕ) (c : ℝ)
    (hX : 1 ≤ X) (hH : H ≤ X) (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1)
    (hsieve : ∀ k ∈ Finset.Icc 1 K, corr a X H k ≤ c * (X : ℝ))
    (hc : 0 ≤ c) (hKH : 112 * c * (K : ℝ) ≤ (H : ℝ)) :
    weightCorr a X H K ≤ (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  unfold weightCorr
  have h1 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact mul_le_mul_of_nonneg_left (hsieve k hk) (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ))
      = (c * (X : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have h3 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 K, (H : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro k _
          exact_mod_cast Nat.sub_le H k
      _ = (K : ℝ) * (H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 1 K).card = K := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h4 : (c * (X : ℝ)) * ((K : ℝ) * (H : ℝ))
      ≤ (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
    have hstep : (112 * c * (K : ℝ)) * ((X : ℝ) * (H : ℝ))
        ≤ (H : ℝ) * ((X : ℝ) * (H : ℝ)) :=
      mul_le_mul_of_nonneg_right hKH (mul_nonneg hX0 hH0)
    nlinarith [hstep, hX0, hH0]
  calc ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ)) := h1
    _ = (c * (X : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) := h2
    _ ≤ (c * (X : ℝ)) * ((K : ℝ) * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hX0)
    _ ≤ (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := h4

/-- The sharper `5.2%` sieve input: if the band width satisfies `1120·c·K ≤ H`, the
small-lag band carries at most `1/1120` of `X·H²`.  Same argument as
`small_lags_bound`; this is the credit used by the assembly below. -/
lemma small_lags_bound_1120 (a : ℕ → ℝ) (X H K : ℕ) (c : ℝ)
    (hX : 1 ≤ X) (hH : H ≤ X) (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1)
    (hsieve : ∀ k ∈ Finset.Icc 1 K, corr a X H k ≤ c * (X : ℝ))
    (hc : 0 ≤ c) (hKH : 1120 * c * (K : ℝ) ≤ (H : ℝ)) :
    weightCorr a X H K ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  unfold weightCorr
  have h1 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact mul_le_mul_of_nonneg_left (hsieve k hk) (Nat.cast_nonneg _)
  have h2 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ))
      = (c * (X : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have h3 : ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) ≤ (K : ℝ) * (H : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 K, (H : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro k _
          exact_mod_cast Nat.sub_le H k
      _ = (K : ℝ) * (H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc 1 K).card = K := by
            rw [Nat.card_Icc]
            omega
          rw [hcard]
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h4 : (c * (X : ℝ)) * ((K : ℝ) * (H : ℝ))
      ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
    have hstep : (1120 * c * (K : ℝ)) * ((X : ℝ) * (H : ℝ))
        ≤ (H : ℝ) * ((X : ℝ) * (H : ℝ)) :=
      mul_le_mul_of_nonneg_right hKH (mul_nonneg hX0 hH0)
    nlinarith [hstep, hX0, hH0]
  calc ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * (c * (X : ℝ)) := h1
    _ = (c * (X : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) := h2
    _ ≤ (c * (X : ℝ)) * ((K : ℝ) * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hX0)
    _ ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := h4

/-- **TODO 4 (proved once the diagonal is accounted for)**: combining the two lag
bands with the diagonal term `H·T₀` gives the second-moment bound `h2`.  The credits
are the ones of the corrected analysis (`1/100 + 2/1120 + 2·51/100 ≤ 17/16`). -/
lemma second_moment_of_lag_bounds (a : ℕ → ℝ) (X H K : ℕ)
    (hX : 1 ≤ X) (hH : H ≤ X) (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1) (hK0 : 1 ≤ K)
    (hdiag : (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
              ≤ (1 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2)
    (hA : weightCorr a X H K ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2)
    (hB : LargeLagsBound a X H K) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hmain := sum_sq_le_shifted a X H hX hH ha
  have hw : ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
      = weightCorr a X H K
        + ∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k := by
    rw [weightCorr]
    exact sum_Icc_split (f := fun k => ((H - k : ℕ) : ℝ) * corr a X H k) hK0 hK
  have hB' : ∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := hB
  have hsum : (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
      + 2 * ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
      ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
    rw [hw]
    nlinarith [hdiag, hA, hB']
  exact le_trans hmain hsum

/-- **TODO 5 (relaxed first moment, proved)**: `∑_t S_t = X·H` is false for `a = Λ − 1`
(the true value carries `1 − 1/log X`), so the assembly uses a mean bound.  The
deviation is measured on the scale `X·H` — the scale of `∑_t S_t` — which is what
makes the `1/8 = 1/16 + 1/16` split of the README come out. -/
theorem centred_moment_of_mean_bound (a : ℕ → ℝ) (X H : ℕ)
    (h1 : |∑ t ∈ Finset.Ico X (2 * X), winSum a H t - (X : ℝ) * (H : ℝ)|
            ≤ (1 / 32 : ℝ) * (X : ℝ) * (H : ℝ))
    (h2 : ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
            ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t - (H : ℝ)) ^ 2
      ≤ (1 / 8 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  have hv := Vc_identity a X H
  have hlo : (X : ℝ) * (H : ℝ) - (1 / 32 : ℝ) * (X : ℝ) * (H : ℝ)
      ≤ ∑ t ∈ Finset.Ico X (2 * X), winSum a H t := by
    have := (abs_le.mp h1).1
    linarith
  nlinarith [hv, hlo, h2]


end WindowMoments
