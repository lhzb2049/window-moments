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

**Gate B v3（当前形态）**：唯一的开放内容被压缩进 `def ... : Prop`（`TotalCorrBound`），
本文件**不含任何未完成证明**；`LargeLagsBound` 的 `def` 按硬规则保留，供线上仓库引用。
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



/-! ## Gate B · v2（按 `LargeLagsBound.md` 规格单重做）

**判决摘要**（推导、反例、数值实测见 `LargeLagsBound_plan.md`）：

* 规格单 §1 的 `LargeLagsBound`（额度 `51/100·X·H²`）按原样进入 Lean；
* 规格单 §3 的数值经独立复核**正确**：偶数 `k` 上 `𝔖(k)` 的均值 → `2.0000`，
  `∑_{k=1}^{H−1}(H−k)·𝔖(k)/H² → 0.5000`，故 HL 主项 = `0.5·X·H²`，`51/100` 给出 2% 相对余量；
* 规格单 §2 的"数学读法"有两处要改：有序对要除以 2（上三角只数一次），且 `∑_t S_t²` 还要加对角项；
* **链上必须补对角项**：`17/16 = 2·(1/112) + 2·(51/100) + 69/2800`，其中 `69/2800 ≈ 0.02464`
  是留给 `D = H·∑_{n∈big} a n²` 的全部额度（`a = Λ−1` 时 `D ≈ X·H·log X`，
  于是 `H ≥ 40.6·log X`，即 `X ≳ 10^{238}`）。

v2 稿本中**只有 `large_lags_bound` 一处未完成证明**（= 唯一的开放点：HL 型加权相关）。

## v3 重构（本文件的当前形态）

v3 把**开放输入从"两段式"换成"总量口径"**：

* 新增 `def TotalCorrBound ... : Prop`：`∑_{k=1}^{H−1}(H−k)·T_k ≤ (51/100)·X·H²`
  （**全部**滞后的三角加权和；HL 主项同样是 `0.5·X·H²`，同样留 2% 相对余量）；
* 由 `corr ≥ 0`（`corr_nonneg`）得"大滞后段 ≤ 总量"，于是 `lemma large_lags_bound`
  **不再是开放点**，它变成 `TotalCorrBound` 的推论（`LargeLagsBound` 的 `def` 保留不动）；
* 装配定理 `second_moment_of_lag_bounds_total`：`2·(51/100) + 17/400 = 17/16`，
  对角项额度由 `69/2800 ≈ 0.02464` 放宽到 `17/400 = 0.0425`，
  于是 `H ≥ 23.53·log X`，即 `X ≳ 10^{79}`（v2 是 `10^{237}`）；
* 另附两段式装配 `second_moment_of_lag_bounds_split`（`1/1120` 小滞后 + `LargeLagsBound`
  + `57/1400` 对角项 ⇒ `17/16`），对应门槛 `X ≳ 10^{86}`；
* 新增 `small_lags_bound_1120`（`1/1120` 版）与 `centred_moment_of_mean_bound`
  （一阶矩改用**偏差界** `|∑_t S_t − X·H| ≤ (1/32)·X·H`，结论 `X·H²/8`）。

**本文件不含任何未完成证明**：唯一的开放内容被压缩进两个 `def ... : Prop`
（`TotalCorrBound`、`LargeLagsBound`），符合"合入线上仓库必须 0 未完成证明"的硬规则。 -/


/-- The lag-`k` correlation `T_k = ∑_{n ∈ big, n+k ∈ big} a n · a (n+k)`. -/
noncomputable def corr (a : ℕ → ℝ) (X H k : ℕ) : ℝ :=
  ∑ n ∈ big X H, a n * (if n + k ∈ big X H then a (n + k) else 0)

/-- The triangular-weighted sum `∑_{k=1}^{K} (H − k)·T_k`. -/
noncomputable def weightCorr (a : ℕ → ℝ) (X H K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k

/-- **规格单 §1（原样）**：大滞后段（`k > K`）的三角加权相关上界，额度 `51/100·X·H²`。

数学含义：`∑_{k>K}(H−k)·T_k` 是"上三角中滞后 > K 的点对"的加权总相关
（**无序对只数一次**；若写成有序对求和要除以 2）。
HL 主项 = `0.5·X·H²`（偶数 `k` 上 `𝔖(k)` 的均值 → 2，`∑_{k 偶}(H−k) ≈ H²/4`），
所以这是 `(1 + 2%)` 的相对余量。 -/
def LargeLagsBound (a : ℕ → ℝ) (X H K : ℕ) : Prop :=
  ∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
    ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2

/-- **总量口径（v3 的唯一开放输入）**：全部滞后的三角加权和一次性上界。

`∑_{k=1}^{H−1}(H−k)·T_k` 正是 `sum_sq_le_shifted` 右侧的非对角部分（"上三角只数一次"口径），
HL 主项同样是 `0.5·X·H²`（`∑_{k 偶}(H−k) ≈ H²/4`，`𝔖` 的均值 → 2），
所以 `51/100` 同样给出 2% 的相对余量。

与规格单 §1 的 `LargeLagsBound`（只约束 `k > K`）相比，本形式**更强**：它一次覆盖全部滞后。
好处是链上不再需要"小滞后段"的筛法假设，预算变成

  `2·(51/100) + 17/400 = 17/16`

其中对角项额度由 `69/2800 ≈ 0.02464` 放宽到 `17/400 = 0.0425`，
于是 `H ≥ 23.53·log X`（`X ≳ 10^{79}`，v2 是 `10^{237}`）。

由于 `corr ≥ 0`（见 `corr_nonneg`），本形式**蕴含** `LargeLagsBound`（见 `large_lags_bound`）。 -/
def TotalCorrBound (a : ℕ → ℝ) (X H : ℕ) : Prop :=
  ∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k
    ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2

/-- `corr` 的定义体与 `sum_sq_le_shifted` 里的内层和是同一个表达式（`rfl` 即可）。 -/
lemma corr_eq_inner (a : ℕ → ℝ) (X H k : ℕ) :
    (∑ n ∈ big X H, a n * (if n + k ∈ big X H then a (n + k) else 0))
      = corr a X H k := rfl
/-- `corr ≥ 0` whenever `a ≥ 0`. -/
lemma corr_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (X H k : ℕ) :
    0 ≤ corr a X H k := by
  classical
  unfold corr
  refine Finset.sum_nonneg ?_
  intro n _
  by_cases h : n + k ∈ big X H
  · rw [if_pos h]
    exact mul_nonneg (ha n) (ha (n + k))
  · rw [if_neg h]
    simp only [Nat.cast_zero, mul_zero]
    exact le_refl 0

/-- **下标集拆分**：把 `Icc a b` 在 `c` 处切成 `Icc a c` 与 `Icc (c+1) b`。

只用本仓库已经在用的引理（`sum_add_distrib` / `sum_congr` / `sum_filter`），
不依赖 `Finset.sum_union` 的具体签名（若你的 Mathlib 版本可用，
一行 `Finset.sum_union` 也能得到同一结论）。 -/
lemma sum_Icc_split (f : ℕ → ℝ) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (∑ k ∈ Finset.Icc a b, f k)
      = (∑ k ∈ Finset.Icc a c, f k) + (∑ k ∈ Finset.Icc (c + 1) b, f k) := by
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

/-- **小滞后段（可证）**：筛法给出的逐滞后上界 `hsieve`（形式 `T_k ≤ c·X`，
其中 `c = 8·𝔖(k)` 的粗化，例如 `c = 16` 或 `32`）加上权重占比条件
`hKH : 112·c·K ≤ H`，给出 `∑_{k≤K}(H−k)·T_k ≤ X·H²/112`。

对 `c = 16`（需要 `𝔖(k) ≤ 2`）取 `K ≤ H/1792`；对 `c = 32`（`𝔖(k) ≤ 4`）取 `K ≤ H/3584`。
若把小滞后段再缩小 10 倍（`K ≤ H/17920`），额度降到 `1/1120`，
对角项的额度从 `69/2800` 增加到 `57/1400`（见下方预算一节）。 -/
lemma small_lags_bound (a : ℕ → ℝ) (X H K : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1) (c : ℕ)
    (hsieve : ∀ k ∈ Finset.Icc 1 K, corr a X H k ≤ (c : ℝ) * (X : ℝ))
    (hKH : 112 * c * K ≤ H) :
    weightCorr a X H K ≤ (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hcard : (Finset.Icc 1 K).card ≤ K := by
    rw [Nat.card_Icc]
    omega
  have hwk : (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) ≤ (K : ℝ) * (H : ℝ) := by
    calc (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 K, (H : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hkH : k ≤ H := by omega
          have hle : ((H - k : ℕ) : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast (by omega : H - k ≤ H)
          linarith
      _ = (Finset.Icc 1 K).card * (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (H : ℝ) := by
          have hcard' : ((Finset.Icc 1 K).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard' (by positivity)
  have hmain : weightCorr a X H K
      ≤ (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
    unfold weightCorr
    calc (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k)
        ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * ((c : ℝ) * (X : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact mul_le_mul_of_nonneg_left (hsieve k hk) (by positivity)
      _ = (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
          rw [Finset.sum_mul]
  have hKH' : (112 : ℝ) * (c : ℝ) * (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast hKH
  have hcK : (c : ℝ) * (K : ℝ) ≤ (H : ℝ) / 112 := by
    nlinarith [hKH']
  calc weightCorr a X H K
      ≤ (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := hmain
    _ ≤ ((K : ℝ) * (H : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
          have hnonneg : (0 : ℝ) ≤ (c : ℝ) * (X : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right hwk hnonneg
    _ = ((c : ℝ) * (K : ℝ)) * (H : ℝ) * (X : ℝ) := by ring
    _ ≤ ((H : ℝ) / 112) * (H : ℝ) * (X : ℝ) := by
          have h1 : ((c : ℝ) * (K : ℝ)) * (X : ℝ) ≤ ((H : ℝ) / 112) * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcK (by positivity)
          have h2 : ((c : ℝ) * (K : ℝ)) * (X : ℝ) * (H : ℝ)
              ≤ ((H : ℝ) / 112) * (X : ℝ) * (H : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          convert h2 using 1 <;> ring
    _ = (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by ring

/-- **小滞后段（`1/1120` 版）**：把筛法段再缩小 10 倍。

与 `small_lags_bound`（`1/112` 版）完全平行，只把常数 `112` 换成 `1120`：
`hsieve` 给出 `T_k ≤ c·X`，权重占比条件变成 `1120·c·K ≤ H`，于是
`∑_{k≤K}(H−k)·T_k ≤ X·H²/1120`。

用途：`second_moment_of_lag_bounds_split` 的收紧预算
`2·(1/1120) + 2·(51/100) + 57/1400 = 17/16`（对应 `X ≳ 10^{86}`）。 -/
lemma small_lags_bound_1120 (a : ℕ → ℝ) (X H K : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1) (c : ℕ)
    (hsieve : ∀ k ∈ Finset.Icc 1 K, corr a X H k ≤ (c : ℝ) * (X : ℝ))
    (hKH : 1120 * c * K ≤ H) :
    weightCorr a X H K ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hcard : (Finset.Icc 1 K).card ≤ K := by
    rw [Nat.card_Icc]
    omega
  have hwk : (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) ≤ (K : ℝ) * (H : ℝ) := by
    calc (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 K, (H : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hkH : k ≤ H := by omega
          have hle : ((H - k : ℕ) : ℝ) ≤ (H : ℝ) := by
            exact_mod_cast (by omega : H - k ≤ H)
          linarith
      _ = (Finset.Icc 1 K).card * (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (H : ℝ) := by
          have hcard' : ((Finset.Icc 1 K).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard' (by positivity)
  have hmain : weightCorr a X H K
      ≤ (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
    unfold weightCorr
    calc (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k)
        ≤ ∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * ((c : ℝ) * (X : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact mul_le_mul_of_nonneg_left (hsieve k hk) (by positivity)
      _ = (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
          rw [Finset.sum_mul]
  have hKH' : (1120 : ℝ) * (c : ℝ) * (K : ℝ) ≤ (H : ℝ) := by exact_mod_cast hKH
  have hcK : (c : ℝ) * (K : ℝ) ≤ (H : ℝ) / 1120 := by
    nlinarith [hKH']
  calc weightCorr a X H K
      ≤ (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ)) * ((c : ℝ) * (X : ℝ)) := hmain
    _ ≤ ((K : ℝ) * (H : ℝ)) * ((c : ℝ) * (X : ℝ)) := by
          have hnonneg : (0 : ℝ) ≤ (c : ℝ) * (X : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right hwk hnonneg
    _ = ((c : ℝ) * (K : ℝ)) * (H : ℝ) * (X : ℝ) := by ring
    _ ≤ ((H : ℝ) / 1120) * (H : ℝ) * (X : ℝ) := by
          have h1 : ((c : ℝ) * (K : ℝ)) * (X : ℝ) ≤ ((H : ℝ) / 1120) * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcK (by positivity)
          have h2 : ((c : ℝ) * (K : ℝ)) * (X : ℝ) * (H : ℝ)
              ≤ ((H : ℝ) / 1120) * (X : ℝ) * (H : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          convert h2 using 1 <;> ring
    _ = (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by ring

/-- **开放点 → 规格单 §1 的桥**：总量口径 ⇒ 大滞后段（**已证**）。

因为 `corr ≥ 0`（`corr_nonneg`）且 `k ≤ H−1` 时 `H−k ≥ 0`，"小滞后段"非负，
于是"大滞后段"（一个子集和）不超过"全部滞后"的总和：

  `∑_{k>K}(H−k)·T_k ≤ ∑_{k=1}^{H−1}(H−k)·T_k ≤ (51/100)·X·H²`.

这就把 v2 中唯一的开放点消掉了：开放内容全部压缩进 `def TotalCorrBound ... : Prop`。 -/
lemma large_lags_bound (a : ℕ → ℝ) (X H K : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) (hK : 1 ≤ K) (hK' : K ≤ H - 1)
    (hT : TotalCorrBound a X H) :
    LargeLagsBound a X H K := by
  classical
  have hsplit := sum_Icc_split (f := fun k => ((H - k : ℕ) : ℝ) * corr a X H k)
    (a := 1) (b := H - 1) (c := K) (hac := hK) (hcb := hK')
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      (0 : ℝ) ≤ ((H - k : ℕ) : ℝ) * corr a X H k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hklt : k < H := by omega
    have hnat : (0 : ℕ) ≤ H - k := by omega
    have hHmk : (0 : ℝ) ≤ ((H - k : ℕ) : ℝ) := by exact_mod_cast hnat
    exact mul_nonneg hHmk (corr_nonneg ha X H k)
  have hsmall : (0 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 K, ((H - k : ℕ) : ℝ) * corr a X H k) :=
    Finset.sum_nonneg hterm
  have hlarge : (∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) := by
    rw [hsplit]
    linarith
  unfold LargeLagsBound
  unfold TotalCorrBound at hT
  exact hlarge.trans hT

/-- **粘合（可证）**：小滞后段 + `LargeLagsBound` + **对角项** ⇒ 二阶矩上界。

对角项 `D = H·∑_{n∈big} a n²` 是原仓库三条命题里缺失的那一项：
`a = Λ−1`（素数处取 `log p − 1`，其余取 0）时 `D ≈ X·H·log X`，
所以要 `D ≤ (69/2800)·X·H²` 等价于 `H ≥ 40.6·log X`（即 `X ≳ 10^{238}`）。 -/
lemma second_moment_of_lag_bounds (a : ℕ → ℝ) (X H K : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1) (h0 : 1 ≤ K)
    (hA : weightCorr a X H K ≤ (1 / 112 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2)
    (hB : LargeLagsBound a X H K)
    (hdiag : (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
              ≤ (69 / 2800 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hsplit : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      = weightCorr a X H K
        + (∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) := by
    -- 显式给出 `a`、`b`、`c`，避免 `rw` 时隐参数无法确定
    have h := sum_Icc_split (f := fun k => ((H - k : ℕ) : ℝ) * corr a X H k)
      (a := 1) (b := H - 1) (c := K) (hac := by omega) (hcb := hK)
    rw [h]
    simp [weightCorr]
  have hB' : (∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := hB
  have hW : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ ((1 / 112 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2 := by
    rw [hsplit]
    have h := add_le_add hA hB'
    linarith
  calc (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2)
      ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) :=
          sum_sq_le_shifted a X H hX hH ha
    _ ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * (((1 / 112 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) := by
          have h2 : 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
              ≤ 2 * (((1 / 112 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hW (by norm_num)
          linarith
    _ ≤ (69 / 2800 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2
        + 2 * (((1 / 112 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) := by
          have h2 := hdiag
          linarith
    _ = (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by ring

/-- **总量口径的装配（v3 主链）**：`TotalCorrBound` + 对角项 ⇒ 二阶矩上界 `17/16·X·H²`。

预算：`2·(51/100) + 17/400 = 17/16`。
其中 `17/400 = 0.0425` 是留给对角项 `D = H·∑_{n∈big} a n²` 的全部额度，
比 v2 的 `69/2800 ≈ 0.02464` 宽了 `1.726` 倍，于是
`D ≈ X·H·log X` 要求 `H ≥ 23.53·log X`，即 `X ≳ 10^{79}`（v2 是 `10^{237}`）。 -/
lemma second_moment_of_lag_bounds_total (a : ℕ → ℝ) (X H : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n)
    (hT : TotalCorrBound a X H)
    (hdiag : (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
              ≤ (17 / 400 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hsumcorr : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      = (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) *
          (∑ n ∈ big X H, a n * (if n + k ∈ big X H then a (n + k) else 0))) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [corr_eq_inner a X H k]
  have h2 : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := hT
  have hmain := sum_sq_le_shifted a X H hX hH ha
  rw [← hsumcorr] at hmain
  calc (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2)
      ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) := hmain
    _ ≤ (17 / 400 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2
        + 2 * ((51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) := by
          have hmul : 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
              ≤ 2 * ((51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
          linarith
    _ = (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by ring

/-- **两段式装配（收紧版）**：`small_lags_bound_1120` + `LargeLagsBound` + 对角项 ⇒ `17/16·X·H²`。

预算：`2·(1/1120) + 2·(51/100) + 57/1400 = 17/16`（余量 `86/2800 ≈ 0.0307`，
其中 `57/1400 = 0.040714` 是留给对角项的额度 ⇒ `H ≥ 24.56·log X`，即 `X ≳ 10^{86}`）。

这里的 `LargeLagsBound` 可以由 `large_lags_bound` 从 `TotalCorrBound` 得到，
所以本定理与 `second_moment_of_lag_bounds_total` 是同一开放输入的两种装配方式：
总量口径给 `17/400`（`10^{79}`），两段式给 `57/1400`（`10^{86}`）。 -/
lemma second_moment_of_lag_bounds_split (a : ℕ → ℝ) (X H K : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (ha : ∀ n, 0 ≤ a n) (hK : K ≤ H - 1) (h0 : 1 ≤ K)
    (hA : weightCorr a X H K ≤ (1 / 1120 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2)
    (hB : LargeLagsBound a X H K)
    (hdiag : (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
              ≤ (57 / 1400 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
      ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  classical
  have hsplit : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      = weightCorr a X H K
        + (∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) := by
    have h := sum_Icc_split (f := fun k => ((H - k : ℕ) : ℝ) * corr a X H k)
      (a := 1) (b := H - 1) (c := K) (hac := h0) (hcb := hK)
    rw [h]
    simp [weightCorr]
  have hB' : (∑ k ∈ Finset.Icc (K + 1) (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ (51 / 100 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := hB
  have hW : (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
      ≤ ((1 / 1120 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2 := by
    rw [hsplit]
    have h := add_le_add hA hB'
    linarith
  calc (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2)
      ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k) :=
          sum_sq_le_shifted a X H hX hH ha
    _ ≤ (H : ℝ) * (∑ n ∈ big X H, (a n) ^ 2)
        + 2 * (((1 / 1120 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) := by
          have h2 : 2 * (∑ k ∈ Finset.Icc 1 (H - 1), ((H - k : ℕ) : ℝ) * corr a X H k)
              ≤ 2 * (((1 / 1120 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hW (by norm_num)
          linarith
    _ ≤ (57 / 1400 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2
        + 2 * (((1 / 1120 : ℝ) + (51 / 100 : ℝ)) * (X : ℝ) * (H : ℝ) ^ 2) := by
          have h2 := hdiag
          linarith
    _ ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
          have hnum : (57 / 1400 : ℝ) + 2 * ((1 / 1120 : ℝ) + (51 / 100 : ℝ))
              ≤ (17 / 16 : ℝ) := by norm_num
          have hXH : (0 : ℝ) ≤ (X : ℝ) * (H : ℝ) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hnum hXH
          convert hmul using 1 <;> ring


/-! ### 预算常数（机器可检）

链的预算是：`17/16 = 2·(小滞后) + 2·(大滞后) + 对角项`。
下面三条 `example` 把三个常数关系写成可被 `norm_num` 检查的事实。 -/

section Budget

/-- 规格单的 2% 相对余量：`51/100 = (1 + 2%)·0.5`。 -/
example : (51 / 100 : ℝ) = ((1 : ℝ) + 1 / 50) * (1 / 2 : ℝ) := by norm_num

/-- 预算等式（小滞后 `1/112`、大滞后 `51/100`）：余下 `69/2800 ≈ 0.02464` 给对角项。 -/
example : (17 / 16 : ℝ) = 2 * ((1 / 112 : ℝ) + (51 / 100 : ℝ)) + (69 / 2800 : ℝ) := by norm_num

/-- 若把小滞后段缩到 `1/1120`，对角项额度增加到 `57/1400 ≈ 0.04071`。 -/
example : (17 / 16 : ℝ) = 2 * ((1 / 1120 : ℝ) + (51 / 100 : ℝ)) + (57 / 1400 : ℝ) := by norm_num

/-- **v3 总量口径的预算**：`2·(51/100) + 17/400 = 17/16`
（对角项额度 `17/400 = 0.0425`，比 v2 的 `69/2800 ≈ 0.02464` 宽 `1.726` 倍）。 -/
example : (17 / 16 : ℝ) = 2 * (51 / 100 : ℝ) + (17 / 400 : ℝ) := by norm_num

/-- 两段式的等价写法：`2·(1/1120) + 2·(51/100) + 57/1400 = 17/16`。 -/
example : (17 / 16 : ℝ) = 2 * ((1 / 1120 : ℝ) + (51 / 100 : ℝ)) + (57 / 1400 : ℝ) := by norm_num

/-- README v2 的收紧版：`1/100 + 2·(1/1120) + 2·(51/100) = 2889/2800`（≤ `17/16`）。 -/
example : (1 / 100 : ℝ) + 2 * (1 / 1120 : ℝ) + 2 * (51 / 100 : ℝ) = (2889 / 2800 : ℝ) := by norm_num

/-- `17/16 − 2·(31/32) + 1 = 1/8`：`centred_moment_of_mean_bound` 的等号账
（一阶矩偏差 `1/32` 贡献 `1/16`，二阶矩余量贡献 `1/16`）。 -/
example : (17 / 16 : ℝ) - 2 * (31 / 32 : ℝ) + 1 = (1 / 8 : ℝ) := by norm_num

end Budget


/-- **收尾（条件式）**：一阶矩 + 二阶矩上界 ⇒ 居中二阶矩 ≤ `X·H²/16`。

（`a = Λ−1` 时严格的一阶矩是 `X·H·(1 − 1/log X)`，不是 `X·H`；
偏差项 `X·(H/log X)²` 相对 `X·H²/16` 可忽略，见 `LargeLagsBound_plan.md` §4。）

**注意**：本引理的 `h1` 是严格等式 `∑_t S_t = X·H`，对 `a = Λ−1` **不成立**；
`a = Λ−1` 的口径请用 `centred_moment_of_mean_bound`（一阶矩改成 `(1/32)·X·H` 的偏差界，
结论 `X·H²/8`）。 -/
theorem centred_moment_of_sq_bound (a : ℕ → ℝ) (X H : ℕ)
    (h1 : ∑ t ∈ Finset.Ico X (2 * X), winSum a H t = (X : ℝ) * (H : ℝ))
    (h2 : ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2
            ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    ∑ t ∈ Finset.Ico X (2 * X), (winSum a H t - (H : ℝ)) ^ 2
      ≤ (X : ℝ) * (H : ℝ) ^ 2 / 16 := by
  rw [Vc_identity]
  rw [h1]
  nlinarith [h2]

/-- **收尾（`a = Λ−1` 口径）**：一阶矩**偏差界** + 二阶矩上界 ⇒ 居中二阶矩 ≤ `X·H²/8`。

`a = Λ−1`（素数处取 `log p − 1`，其余取 0）时一阶矩不是严格等式 `∑_t S_t = X·H`
（真值是 `X·H·(1 − 1/log X)`），因此把 `h1` 换成偏差界
`|∑_t S_t − X·H| ≤ (1/32)·X·H`。

账（`Vc_identity`）：
  `∑(S−H)² = ∑S² − 2H·∑S + X·H²`
    ≤ (17/16)·X·H² − 2·H·(31/32)·X·H + X·H²
    = (17 − 31 + 16)/16·X·H² = (1/8)·X·H²`.

其中 `1/16` 来自二阶矩余量、`1/16` 来自一阶矩偏差（`2·H·(1/32)·X·H`）。

锐性：若 `h1` 与 `h2` 同时取等，则结论也取等 ⇒ 在 `1/32` 的偏差尺度下常数不能再改小。
注意 `1/32` 这个偏差尺度对真实权 `a = log p − 1` 是**宽松**的：
实际偏差 ≈ `X·H/log X`，故只需 `log X ≥ 32`（`X ≥ 10^{13.9}`）。 -/
theorem centred_moment_of_mean_bound (a : ℕ → ℝ) (X H : ℕ)
    (h1 : |(∑ t ∈ Finset.Ico X (2 * X), winSum a H t) - (X : ℝ) * (H : ℝ)|
            ≤ (1 / 32 : ℝ) * (X : ℝ) * (H : ℝ))
    (h2 : (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t) ^ 2)
            ≤ (17 / 16 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2) :
    (∑ t ∈ Finset.Ico X (2 * X), (winSum a H t - (H : ℝ)) ^ 2)
      ≤ (1 / 8 : ℝ) * (X : ℝ) * (H : ℝ) ^ 2 := by
  rw [Vc_identity]
  have habs := abs_le.mp h1
  have hS : (∑ t ∈ Finset.Ico X (2 * X), winSum a H t)
      ≥ (31 / 32 : ℝ) * (X : ℝ) * (H : ℝ) := by
    nlinarith [habs.1, habs.2]
  have hmul : (2 : ℝ) * (H : ℝ) * (31 / 32 : ℝ) * (X : ℝ) * (H : ℝ)
      ≤ (2 : ℝ) * (H : ℝ) * (∑ t ∈ Finset.Ico X (2 * X), winSum a H t) := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ))
    nlinarith [h]
  nlinarith [h2, hmul]


end WindowMoments
