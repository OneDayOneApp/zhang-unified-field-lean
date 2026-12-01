import Cutoff

/-!
# 三维网格单位分解

把一维光滑帽（`Cutoff.hat`）按坐标相乘，得到三维网格上的单位分解：

`gridPsi3 a h k0 k1 k2 x = hat k0 ((x₀-a₀)/h) · hat k1 ((x₁-a₁)/h) · hat k2 ((x₂-a₂)/h)`

* 支撑落在单元 `∏ i [a i + k i h, a i + (k i + 2) h]` 内（闭包上为零）；
* 三个方向求和得到 `1`（在网格内部）。

这是 F2：把“盒子上的弱形式”推广到“任意避开奇点的紧支撑”的准备。
-/

namespace ZhangUnifiedField

open scoped BigOperators

/-- 一维帽函数在 `ContDiff ℝ 1` 层面的光滑性。 -/
theorem hat_contDiff_one (k : ℤ) : ContDiff ℝ 1 (hat k) := by
  unfold hat
  have hs : ContDiff ℝ 1 (fun x : ℝ => x.smoothTransition) := by
    simpa using (Real.smoothTransition.contDiff (n := (1 : ENat)))
  have h1 : ContDiff ℝ 1 (fun x : ℝ => Real.smoothTransition (x - k)) := by
    have h : ContDiff ℝ 1 (fun x : ℝ => x - (k : ℝ)) := contDiff_id.sub contDiff_const
    have := ContDiff.comp (n := 1) hs h
    simpa [Function.comp_def] using this
  have h2 : ContDiff ℝ 1 (fun x : ℝ => Real.smoothTransition (x - k - 1)) := by
    have h : ContDiff ℝ 1 (fun x : ℝ => x - (k : ℝ) - 1) :=
      (contDiff_id.sub contDiff_const).sub contDiff_const
    have := ContDiff.comp (n := 1) hs h
    simpa [Function.comp_def] using this
  exact h1.sub h2

/-- 有限网格上的帽函数求和为 1。 -/
theorem sum_hat_range_eq_one (N : ℕ) (t : ℝ) (h1 : 1 ≤ t) (hN : t ≤ (N : ℝ)) :
    (Finset.range N).sum (fun k => hat (k : ℤ) t) = 1 := by
  rw [sum_hat_range]
  rw [Real.smoothTransition.one_of_one_le h1]
  rw [Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
  ring

/-- 三个坐标方向上的乘积单位分解。 -/
noncomputable def gridPsi3 (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  hat (k0 : ℤ) ((x 0 - a 0) / h) * hat (k1 : ℤ) ((x 1 - a 1) / h) *
    hat (k2 : ℤ) ((x 2 - a 2) / h)

theorem gridPsi3_nonneg (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ) :
    0 ≤ gridPsi3 a h k0 k1 k2 x := by
  unfold gridPsi3
  have h0 := hat_nonneg (k0 : ℤ) ((x 0 - a 0) / h)
  have h1 := hat_nonneg (k1 : ℤ) ((x 1 - a 1) / h)
  have h2 := hat_nonneg (k2 : ℤ) ((x 2 - a 2) / h)
  exact mul_nonneg (mul_nonneg h0 h1) h2

/-- 第 0 坐标越界时为零。 -/
theorem gridPsi3_eq_zero_left (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h0 : (x 0 - a 0) / h ≤ (k0 : ℝ)) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_le h0]
  ring

/-- 第 0 坐标越上界时为零。 -/
theorem gridPsi3_eq_zero_left_ge (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h0 : (k0 : ℝ) + 2 ≤ (x 0 - a 0) / h) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_ge h0]
  ring

/-- 第 1 坐标越界时为零。 -/
theorem gridPsi3_eq_zero_mid (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h1 : (x 1 - a 1) / h ≤ (k1 : ℝ)) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_le h1]
  ring

/-- 第 1 坐标越上界时为零。 -/
theorem gridPsi3_eq_zero_mid_ge (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h1 : (k1 : ℝ) + 2 ≤ (x 1 - a 1) / h) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_ge h1]
  ring

/-- 第 2 坐标越界时为零。 -/
theorem gridPsi3_eq_zero_right (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h2 : (x 2 - a 2) / h ≤ (k2 : ℝ)) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_le h2]
  ring

/-- 第 2 坐标越上界时为零。 -/
theorem gridPsi3_eq_zero_right_ge (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ)
    (h2 : (k2 : ℝ) + 2 ≤ (x 2 - a 2) / h) : gridPsi3 a h k0 k1 k2 x = 0 := by
  unfold gridPsi3
  rw [hat_eq_zero_of_ge h2]
  ring

theorem gridPsi3_contDiff (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) :
    ContDiff ℝ 1 (gridPsi3 a h k0 k1 k2) := by
  unfold gridPsi3
  have h0 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => hat (k0 : ℤ) ((x 0 - a 0) / h)) := by
    have hlin : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x 0 - a 0) / h) := by
      have : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 0 - a 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiff.sub contDiff_const
      simpa using this.div_const h
    exact (hat_contDiff_one (k0 : ℤ)).comp (n := 1) hlin
  have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => hat (k1 : ℤ) ((x 1 - a 1) / h)) := by
    have hlin : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x 1 - a 1) / h) := by
      have : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 1 - a 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiff.sub contDiff_const
      simpa using this.div_const h
    exact (hat_contDiff_one (k1 : ℤ)).comp (n := 1) hlin
  have h2 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => hat (k2 : ℤ) ((x 2 - a 2) / h)) := by
    have hlin : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => (x 2 - a 2) / h) := by
      have : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 2 - a 2) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.sub contDiff_const
      simpa using this.div_const h
    exact (hat_contDiff_one (k2 : ℤ)).comp (n := 1) hlin
  exact (h0.mul h1).mul h2

/-- 三方向求和等于三个一维和之积。 -/
theorem sum_gridPsi3 (a : Fin 3 → ℝ) (h : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    (Finset.range N).sum (fun k0 => (Finset.range N).sum (fun k1 =>
        (Finset.range N).sum (fun k2 => gridPsi3 a h k0 k1 k2 x)))
      = (Finset.range N).sum (fun k => hat (k : ℤ) ((x 0 - a 0) / h)) *
        (Finset.range N).sum (fun k => hat (k : ℤ) ((x 1 - a 1) / h)) *
        (Finset.range N).sum (fun k => hat (k : ℤ) ((x 2 - a 2) / h)) := by
  unfold gridPsi3
  have h1 : (Finset.range N).sum (fun k => hat (k : ℤ) ((x 0 - a 0) / h)) *
      (Finset.range N).sum (fun k => hat (k : ℤ) ((x 1 - a 1) / h))
      = (Finset.range N).sum (fun k0 => (Finset.range N).sum (fun k1 =>
          hat (k0 : ℤ) ((x 0 - a 0) / h) * hat (k1 : ℤ) ((x 1 - a 1) / h))) := by
    rw [Finset.sum_mul_sum]
  rw [h1]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k0 _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k1 _
  rw [Finset.mul_sum]

/-- 网格内部求和为 1。 -/
theorem sum_gridPsi3_eq_one (a : Fin 3 → ℝ) (h : ℝ) (N : ℕ) (x : Fin 3 → ℝ)
    (h0lo : 1 ≤ (x 0 - a 0) / h) (h0hi : (x 0 - a 0) / h ≤ (N : ℝ))
    (h1lo : 1 ≤ (x 1 - a 1) / h) (h1hi : (x 1 - a 1) / h ≤ (N : ℝ))
    (h2lo : 1 ≤ (x 2 - a 2) / h) (h2hi : (x 2 - a 2) / h ≤ (N : ℝ)) :
    (Finset.range N).sum (fun k0 => (Finset.range N).sum (fun k1 =>
        (Finset.range N).sum (fun k2 => gridPsi3 a h k0 k1 k2 x))) = 1 := by
  rw [sum_gridPsi3, sum_hat_range_eq_one N _ h0lo h0hi,
    sum_hat_range_eq_one N _ h1lo h1hi, sum_hat_range_eq_one N _ h2lo h2hi]
  norm_num

end ZhangUnifiedField
