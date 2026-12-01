import FieldSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# 电场的散度为零（P2-11 (b) 的最后一环）

对每个坐标方向 `eᵢ` 走同一条路：

* 从 `hasFDerivAt_fieldCoords` 出发，投影到第 i 个坐标，沿直线 `s ↦ q + s·eᵢ` 求导，
  得到 `HasDerivAt (fun s => (f (q + s·eᵢ)).ᵢ) ((fderiv f q) eᵢ)ᵢ 0`；
* 用 `movingElectricComponent_hasDerivAt`（链式法则）直接算出同一条函数的导数，
  值为 `w·(Q − 3aᵢqᵢ²)`；
* 导数唯一，于是三个对角元被显式确定；相加并用 `Q = q₁² + a(q₂²+q₃²)` 归一为零。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- `ellipsoidSq` 与坐标形式 `Qsq` 在 `coordsVec3` 上一致。 -/
theorem ellipsoidSq_coordsVec3 (β : ℝ) (q : Coords3) :
    ellipsoidSq β (coordsVec3 q) = Qsq β q := by
  rcases q with ⟨a, b, c⟩
  simp only [ellipsoidSq, coordsVec3, Qsq]

/-- `shiftC q d 0 = q`。 -/
theorem shiftC_zero (q d : Coords3) : shiftC q d 0 = q := by
  rcases q with ⟨a, b, c⟩
  rcases d with ⟨x, y, z⟩
  simp only [shiftC, mul_zero, add_zero]

/-- 直线 `s ↦ q + s·d` 的导数。 -/
theorem hasDerivAt_shiftC (q d : Coords3) :
    HasDerivAt (fun s : ℝ => shiftC q d s) d 0 := by
  rcases d with ⟨a, b, c⟩
  have h1 : HasDerivAt (fun s : ℝ => q.1 + a * s) a 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add q.1
  have h2 : HasDerivAt (fun s : ℝ => q.2.1 + b * s) b 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add q.2.1
  have h3 : HasDerivAt (fun s : ℝ => q.2.2 + c * s) c 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add q.2.2
  simpa [shiftC] using HasDerivAt.prodMk h1 (HasDerivAt.prodMk h2 h3)

/-- 沿 `e₁` 的 `fderiv` 方向导数。 -/
theorem deriv_fderiv_x (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (1, 0, 0) s)).1)
      ((fderiv ℝ (fieldCoords β k) q) (1, 0, 0)).1 0 := by
  have hf := hasFDerivAt_fieldCoords β k hq
  have hf' : HasFDerivAt (fieldCoords β k)
      (fderiv ℝ (fieldCoords β k) q) (shiftC q (1, 0, 0) 0) := by
    rw [shiftC_zero]
    exact hf
  have h := (hf'.fst).comp_hasDerivAt (0 : ℝ) (hasDerivAt_shiftC q (1, 0, 0))
  simpa [Function.comp_def] using h

/-- 沿 `e₂` 的 `fderiv` 方向导数（第二分量）。 -/
theorem deriv_fderiv_y (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (0, 1, 0) s)).2.1)
      ((fderiv ℝ (fieldCoords β k) q) (0, 1, 0)).2.1 0 := by
  have hf := hasFDerivAt_fieldCoords β k hq
  have hf' : HasFDerivAt (fieldCoords β k)
      (fderiv ℝ (fieldCoords β k) q) (shiftC q (0, 1, 0) 0) := by
    rw [shiftC_zero]
    exact hf
  have h := ((hf'.snd).fst).comp_hasDerivAt (0 : ℝ) (hasDerivAt_shiftC q (0, 1, 0))
  simpa [Function.comp_def] using h

/-- 沿 `e₃` 的 `fderiv` 方向导数（第三分量）。 -/
theorem deriv_fderiv_z (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (0, 0, 1) s)).2.2)
      ((fderiv ℝ (fieldCoords β k) q) (0, 0, 1)).2.2 0 := by
  have hf := hasFDerivAt_fieldCoords β k hq
  have hf' : HasFDerivAt (fieldCoords β k)
      (fderiv ℝ (fieldCoords β k) q) (shiftC q (0, 0, 1) 0) := by
    rw [shiftC_zero]
    exact hf
  have h := (hf'.snd.snd).comp_hasDerivAt (0 : ℝ) (hasDerivAt_shiftC q (0, 0, 1))
  simpa [Function.comp_def] using h

/-- 第一分量的显式方向导数。 -/
theorem deriv_explicit_x (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (1, 0, 0) s)).1)
      (k / (Qsq β q ^ 2 * Real.sqrt (Qsq β q)) * (Qsq β q - 3 * q.1 ^ 2)) 0 := by
  have hfunQ : (fun s : ℝ => Qsq β (shiftC q (1, 0, 0) s)) =
      (fun s : ℝ => (q.1 + s) ^ 2 + (1 - β ^ 2) * (q.2.1 ^ 2 + q.2.2 ^ 2)) := by
    funext s
    simp [Qsq, shiftC, one_mul]
  have hQ : HasDerivAt (fun s : ℝ => Qsq β (shiftC q (1, 0, 0) s)) (2 * q.1) 0 := by
    rw [hfunQ]
    have h1 : HasDerivAt (fun s : ℝ => (q.1 + s) ^ 2) (2 * q.1) 0 := by
      have h : HasDerivAt (fun s : ℝ => q.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add q.1
      have h2 := h.pow 2
      simp only [Nat.reduceSub, pow_one, mul_one, add_zero] at h2
      exact h2
    have h2 : HasDerivAt (fun _ : ℝ => (1 - β ^ 2) * (q.2.1 ^ 2 + q.2.2 ^ 2)) 0 0 :=
      hasDerivAt_const _ _
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  have hpos : 0 < Qsq β (shiftC q (1, 0, 0) 0) := by
    rw [shiftC_zero]
    exact hq
  have hu : HasDerivAt (fun s : ℝ => (shiftC q (1, 0, 0) s).1) 1 0 := by
    have hfun : (fun s : ℝ => (shiftC q (1, 0, 0) s).1) = (fun s : ℝ => q.1 + s) := by
      funext s
      simp [shiftC, one_mul]
    rw [hfun]
    exact (hasDerivAt_id (0 : ℝ)).const_add q.1
  have hfield : (fun s => (fieldCoords β k (shiftC q (1, 0, 0) s)).1) =
      (fun s => movingElectricComponent k ((shiftC q (1, 0, 0) s).1)
        (Qsq β (shiftC q (1, 0, 0) s))) := by
    funext s
    simp only [fieldCoords, fieldComponent]
  rw [hfield]
  have h := movingElectricComponent_hasDerivAt k hu hQ hpos
  convert h using 1
  simp only [shiftC_zero]
  ring

/-- 第二分量的显式方向导数。 -/
theorem deriv_explicit_y (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (0, 1, 0) s)).2.1)
      (k / (Qsq β q ^ 2 * Real.sqrt (Qsq β q)) *
        (Qsq β q - 3 * (1 - β ^ 2) * q.2.1 ^ 2)) 0 := by
  have hfunQ : (fun s : ℝ => Qsq β (shiftC q (0, 1, 0) s)) =
      (fun s : ℝ => (1 - β ^ 2) * (q.2.1 + s) ^ 2 + (q.1 ^ 2 + (1 - β ^ 2) * q.2.2 ^ 2)) := by
    funext s
    simp only [Qsq, shiftC]
    ring
  have hQ : HasDerivAt (fun s : ℝ => Qsq β (shiftC q (0, 1, 0) s))
      (2 * (1 - β ^ 2) * q.2.1) 0 := by
    rw [hfunQ]
    have h1 : HasDerivAt (fun s : ℝ => (1 - β ^ 2) * (q.2.1 + s) ^ 2)
        (2 * (1 - β ^ 2) * q.2.1) 0 := by
      have h : HasDerivAt (fun s : ℝ => q.2.1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add q.2.1
      have h2 := (h.pow 2).const_mul (1 - β ^ 2)
      norm_num at h2
      rw [show (1 - β ^ 2) * (2 * q.2.1) = 2 * (1 - β ^ 2) * q.2.1 by ring] at h2
      exact h2
    have h2 : HasDerivAt (fun _ : ℝ => (q.1 ^ 2 + (1 - β ^ 2) * q.2.2 ^ 2)) 0 0 :=
      hasDerivAt_const _ _
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  have hpos : 0 < Qsq β (shiftC q (0, 1, 0) 0) := by
    rw [shiftC_zero]
    exact hq
  have hu : HasDerivAt (fun s : ℝ => (shiftC q (0, 1, 0) s).2.1) 1 0 := by
    have hfun : (fun s : ℝ => (shiftC q (0, 1, 0) s).2.1) = (fun s : ℝ => q.2.1 + s) := by
      funext s
      simp [shiftC, one_mul]
    rw [hfun]
    exact (hasDerivAt_id (0 : ℝ)).const_add q.2.1
  have hfield : (fun s => (fieldCoords β k (shiftC q (0, 1, 0) s)).2.1) =
      (fun s => movingElectricComponent k ((shiftC q (0, 1, 0) s).2.1)
        (Qsq β (shiftC q (0, 1, 0) s))) := by
    funext s
    simp only [fieldCoords, fieldComponent]
  rw [hfield]
  have h := movingElectricComponent_hasDerivAt k hu hQ hpos
  convert h using 1
  simp only [shiftC_zero]
  ring

/-- 第三分量的显式方向导数。 -/
theorem deriv_explicit_z (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasDerivAt (fun s => (fieldCoords β k (shiftC q (0, 0, 1) s)).2.2)
      (k / (Qsq β q ^ 2 * Real.sqrt (Qsq β q)) *
        (Qsq β q - 3 * (1 - β ^ 2) * q.2.2 ^ 2)) 0 := by
  have hfunQ : (fun s : ℝ => Qsq β (shiftC q (0, 0, 1) s)) =
      (fun s : ℝ => (1 - β ^ 2) * (q.2.2 + s) ^ 2 + (q.1 ^ 2 + (1 - β ^ 2) * q.2.1 ^ 2)) := by
    funext s
    simp only [Qsq, shiftC]
    ring
  have hQ : HasDerivAt (fun s : ℝ => Qsq β (shiftC q (0, 0, 1) s))
      (2 * (1 - β ^ 2) * q.2.2) 0 := by
    rw [hfunQ]
    have h1 : HasDerivAt (fun s : ℝ => (1 - β ^ 2) * (q.2.2 + s) ^ 2)
        (2 * (1 - β ^ 2) * q.2.2) 0 := by
      have h : HasDerivAt (fun s : ℝ => q.2.2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add q.2.2
      have h2 := (h.pow 2).const_mul (1 - β ^ 2)
      norm_num at h2
      rw [show (1 - β ^ 2) * (2 * q.2.2) = 2 * (1 - β ^ 2) * q.2.2 by ring] at h2
      exact h2
    have h2 : HasDerivAt (fun _ : ℝ => (q.1 ^ 2 + (1 - β ^ 2) * q.2.1 ^ 2)) 0 0 :=
      hasDerivAt_const _ _
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  have hpos : 0 < Qsq β (shiftC q (0, 0, 1) 0) := by
    rw [shiftC_zero]
    exact hq
  have hu : HasDerivAt (fun s : ℝ => (shiftC q (0, 0, 1) s).2.2) 1 0 := by
    have hfun : (fun s : ℝ => (shiftC q (0, 0, 1) s).2.2) = (fun s : ℝ => q.2.2 + s) := by
      funext s
      simp [shiftC, one_mul]
    rw [hfun]
    exact (hasDerivAt_id (0 : ℝ)).const_add q.2.2
  have hfield : (fun s => (fieldCoords β k (shiftC q (0, 0, 1) s)).2.2) =
      (fun s => movingElectricComponent k ((shiftC q (0, 0, 1) s).2.2)
        (Qsq β (shiftC q (0, 0, 1) s))) := by
    funext s
    simp only [fieldCoords, fieldComponent]
  rw [hfield]
  have h := movingElectricComponent_hasDerivAt k hu hQ hpos
  convert h using 1
  simp only [shiftC_zero]
  ring

/-- **电场的散度为零**：`fderiv` 的迹在整个 `{0 < Qsq}` 上为零。 -/
theorem fderiv_trace_fieldCoords (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    ((fderiv ℝ (fieldCoords β k) q) (1, 0, 0)).1
      + ((fderiv ℝ (fieldCoords β k) q) (0, 1, 0)).2.1
      + ((fderiv ℝ (fieldCoords β k) q) (0, 0, 1)).2.2 = 0 := by
  have hx := (deriv_fderiv_x β k hq).unique (deriv_explicit_x β k hq)
  have hy := (deriv_fderiv_y β k hq).unique (deriv_explicit_y β k hq)
  have hz := (deriv_fderiv_z β k hq).unique (deriv_explicit_z β k hq)
  rw [hx, hy, hz]
  simp only [Qsq]
  ring

end ZhangUnifiedField
