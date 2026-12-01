import FieldWeak
import MaxwellSourceReduction

/-!
# 实例化 `MaxwellSourceReduction`：电荷之外的安培–麦克斯韦

`MaxwellSourceReduction.ampere_from_gauss_for_translation` 是纯代数的：
只要导数矩阵满足 `moduleDivergence E = ρ`，由平移对称性得到的磁场就满足
`curl B = ∂ₜE + βρ`。

本文件把电场的**导数矩阵**在“电荷之外”的区域

`Ω = {x | 0 < Qsq β (ofFin x)}`

上实例化进去。由 `FieldBox.fderiv_trace_fieldFin`，其散度恒为零，于是取 `ρ = 0`，
得到：在电荷之外，`curl B = ∂ₜE`（安培–麦克斯韦的无源形式）。

注意：这**不是**完整的分布形式高斯定律——包围电荷的情形（δ 源）仍未处理。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 电荷之外的区域。 -/
def fieldRegion (β : ℝ) : Set (Fin 3 → ℝ) := {x | 0 < Qsq β (ofFin x)}

/-- 电荷之外区域上的第 `(i,j)` 个方向导数（作为函数）。 -/
noncomputable def derivColFun (β k : ℝ) (i j : Fin 3) :
    fieldRegion β → ℝ :=
  fun x => (fderiv ℝ (fieldFin β k) x.val) (Pi.single j 1) i

/-- 电场的导数矩阵：第 `j` 列是沿 `eⱼ` 的方向导数。 -/
noncomputable def fieldDerivCols (β k : ℝ) : Vec3 (Vec3 (fieldRegion β → ℝ)) :=
  ⟨⟨derivColFun β k 0 0, derivColFun β k 1 0, derivColFun β k 2 0⟩,
   ⟨derivColFun β k 0 1, derivColFun β k 1 1, derivColFun β k 2 1⟩,
   ⟨derivColFun β k 0 2, derivColFun β k 1 2, derivColFun β k 2 2⟩⟩

/-- 导数矩阵的散度恒为零（在 `Ω` 上）。 -/
theorem moduleDivergence_fieldDerivCols (β k : ℝ) :
    moduleDivergence (fieldDerivCols β k) = 0 := by
  funext x
  simp only [moduleDivergence, fieldDerivCols, Pi.zero_apply, Pi.add_apply]
  have h := fderiv_trace_fieldFin β k x.2
  rw [Fin.sum_univ_three] at h
  simpa [derivColFun] using h

/-- **电荷之外的安培–麦克斯韦**：由 Gauss 定律 `div E = 0` 与平移关系，
磁场 `B = (-β∂ₓE_y, β∂ₓE_z; …)` 满足 `curl B = ∂ₜE`。 -/
theorem ampere_maxwell_off_charge (β k : ℝ) :
    let E := fieldDerivCols β k
    let B : Vec3 (Vec3 (fieldRegion β → ℝ)) :=
      ⟨axisMagneticColumn β E.x, axisMagneticColumn β E.y, axisMagneticColumn β E.z⟩
    let dtE : Vec3 (fieldRegion β → ℝ) :=
      ⟨-(β • E.x.x), -(β • E.x.y), -(β • E.x.z)⟩
    moduleCurl B = dtE := by
  intro E B dtE
  have h := ampere_from_gauss_for_translation (K := ℝ) β E (0 : fieldRegion β → ℝ)
    (moduleDivergence_fieldDerivCols β k)
  simpa [dtE, B, E] using h

end ZhangUnifiedField
