import GridPartition

/-!
# 盒子上的光滑 bump 函数

在三个坐标上用一维过渡函数的乘积构造（用平方避免绝对值）：

`boxBump c r x = ∏ i, smoothTransition (2 - 2 * (x i - c i)^2 / r^2)`

性质（`0 < r`）：

* `C¹`；
* 若 `2*(x i - c i)^2 ≤ r^2`（即 `|x i - c i| ≤ r/√2`），则等于 1；
* 若 `r^2 ≤ (x i - c i)^2`（即 `|x i - c i| ≥ r`），则等于 0；
* 盒内非负。

这是 F3（有限覆盖 + 单位分解）的零件：给每个覆盖盒配一个 bump，
再用 `g_j / Σ g_j` 归一化成从属覆盖的单位分解。
-/

namespace ZhangUnifiedField

open scoped BigOperators

/-- 盒子上的光滑 bump。 -/
noncomputable def boxBump (c : Fin 3 → ℝ) (r : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, Real.smoothTransition (2 - 2 * (x i - c i) ^ 2 / r ^ 2)

theorem boxBump_nonneg (c : Fin 3 → ℝ) (r : ℝ) (x : Fin 3 → ℝ) :
    0 ≤ boxBump c r x := by
  unfold boxBump
  exact Finset.prod_nonneg (fun i _ => Real.smoothTransition.nonneg _)

/-- 内盒上 bump 等于 1。 -/
theorem boxBump_eq_one {c : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin 3 → ℝ}
    (hx : ∀ i : Fin 3, 2 * (x i - c i) ^ 2 ≤ r ^ 2) : boxBump c r x = 1 := by
  unfold boxBump
  rw [Finset.prod_eq_one]
  intro i _
  rw [Real.smoothTransition.one_of_one_le]
  have h2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  have : 2 * (x i - c i) ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one h2]
    exact hx i
  linarith

/-- 外盒之外 bump 等于 0。 -/
theorem boxBump_eq_zero {c : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin 3 → ℝ}
    {i : Fin 3} (hx : r ^ 2 ≤ (x i - c i) ^ 2) : boxBump c r x = 0 := by
  unfold boxBump
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Real.smoothTransition.zero_of_nonpos]
  have h2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  have hge : 2 ≤ 2 * (x i - c i) ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ h2]
    nlinarith [hx]
  linarith

/-- 内盒内的点使 bump 为正。 -/
theorem boxBump_pos {c : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) {x : Fin 3 → ℝ}
    (hx : ∀ i : Fin 3, 2 * (x i - c i) ^ 2 < r ^ 2) : 0 < boxBump c r x := by
  unfold boxBump
  apply Finset.prod_pos
  intro i _
  apply Real.smoothTransition.pos_of_pos
  have h2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  have : 2 * (x i - c i) ^ 2 / r ^ 2 < 1 := by
    rw [div_lt_one h2]
    exact hx i
  linarith

theorem boxBump_contDiff (c : Fin 3 → ℝ) (r : ℝ) : ContDiff ℝ 1 (boxBump c r) := by
  unfold boxBump
  have hs : ContDiff ℝ 1 (fun t : ℝ => t.smoothTransition) := by
    simpa using (Real.smoothTransition.contDiff (n := (1 : ENat)))
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ =>
      Real.smoothTransition (2 - 2 * (x i - c i) ^ 2 / r ^ 2)) := by
    intro i
    have hlin : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => 2 - 2 * (x i - c i) ^ 2 / r ^ 2) := by
      have hproj : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x i - c i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.sub contDiff_const
      have hsq : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x i - c i) ^ 2) := hproj.pow 2
      have hsum : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x i - c i) ^ 2 + (x i - c i) ^ 2) :=
        hsq.add hsq
      have hmul : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => 2 * (x i - c i) ^ 2) := by
        simpa [two_mul] using hsum
      have hdiv : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => 2 * (x i - c i) ^ 2 / r ^ 2) :=
        hmul.div_const (r ^ 2)
      exact contDiff_const.sub hdiv
    have := ContDiff.comp (n := 1) hs hlin
    simpa [Function.comp_def] using this
  simp only [Fin.prod_univ_three]
  exact ((hcoord 0).mul (hcoord 1)).mul (hcoord 2)

end ZhangUnifiedField
