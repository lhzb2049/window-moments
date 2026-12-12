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

end WindowMoments
