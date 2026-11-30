import SurfaceMeasure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 电场分量的连续性与光滑性（P2-11 (b) 第一步）

散度定理需要电场在挖去奇点后是 `ContinuousOn` 且 `HasFDerivAt`（即至少 C¹）。
本文件先把**解析核心**做掉：把电场写成坐标三元组的函数，证明每个分量
在 `{0 < Q}` 上连续且 C¹。其中

* `Qsq β q = q₁² + (1−β²)(q₂² + q₃²)` 是椭球分母；
* 分量形如 `k·qᵢ / (Qsq·√Qsq)`。

剩下的包装是把它组装成向量值函数（需要 pi 型乘积的 `ContDiffOn` 引理），
以及把 `ContDiffOn` 转成 `HasFDerivAt`。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 坐标形式的椭球分母。 -/
def Qsq (β : ℝ) (q : Coords3) : ℝ :=
  q.1 ^ 2 + (1 - β ^ 2) * (q.2.1 ^ 2 + q.2.2 ^ 2)

/-- `Qsq` 是多项式，因此光滑。 -/
theorem contDiff_Qsq (β : ℝ) : ContDiff ℝ ⊤ (fun q : Coords3 => Qsq β q) := by
  unfold Qsq
  fun_prop

/-- `Qsq` 在 `{0 < Qsq}` 上是 C¹。 -/
theorem contDiffOn_Qsq (β : ℝ) :
    ContDiffOn ℝ 1 (fun q : Coords3 => Qsq β q) {q | 0 < Qsq β q} := by
  unfold Qsq
  fun_prop

/-- 电场的一个分量：`k·proj(q) / (Q·√Q)`。 -/
noncomputable def fieldComponent (β k : ℝ) (proj : Coords3 → ℝ) (q : Coords3) : ℝ :=
  movingElectricComponent k (proj q) (Qsq β q)

/-- 分量在 `{0 < Qsq}` 上连续。 -/
theorem continuousOn_fieldComponent (β k : ℝ) {proj : Coords3 → ℝ}
    (hproj : Continuous proj) :
    ContinuousOn (fieldComponent β k proj) {q | 0 < Qsq β q} := by
  intro q hq
  have hQ : ContinuousAt (fun x : Coords3 => Qsq β x) q :=
    (contDiff_Qsq β).continuous.continuousAt
  have hnum : ContinuousAt (fun x : Coords3 => k * proj x) q :=
    (continuous_const.mul hproj).continuousAt
  have hden : ContinuousAt (fun x : Coords3 => Qsq β x * Real.sqrt (Qsq β x)) q :=
    hQ.mul hQ.sqrt
  have hne : Qsq β q * Real.sqrt (Qsq β q) ≠ 0 :=
    mul_ne_zero (ne_of_gt hq) (ne_of_gt (Real.sqrt_pos.2 hq))
  unfold fieldComponent movingElectricComponent
  exact (hnum.div hden hne).continuousWithinAt

/-- 分量在 `{0 < Qsq}` 上是 C¹。 -/
theorem contDiffOn_fieldComponent (β k : ℝ) {proj : Coords3 → ℝ}
    (hproj : ContDiff ℝ 1 proj) :
    ContDiffOn ℝ 1 (fieldComponent β k proj) {q | 0 < Qsq β q} := by
  unfold fieldComponent movingElectricComponent
  have hQ := contDiffOn_Qsq β
  have hsqrt : ContDiffOn ℝ 1 (fun x : Coords3 => Real.sqrt (Qsq β x)) {q | 0 < Qsq β q} :=
    ContDiffOn.sqrt hQ (fun x hx => ne_of_gt hx)
  have hden : ContDiffOn ℝ 1 (fun x : Coords3 => Qsq β x * Real.sqrt (Qsq β x))
      {q | 0 < Qsq β q} := hQ.mul hsqrt
  have hnum : ContDiffOn ℝ 1 (fun x : Coords3 => k * proj x) {q | 0 < Qsq β q} :=
    (contDiff_const.mul hproj).contDiffOn
  exact hnum.div hden (fun x hx =>
    mul_ne_zero (ne_of_gt hx) (ne_of_gt (Real.sqrt_pos.2 hx)))


/-- 坐标形式的分母与原来的 `ellipsoidSq` 一致。 -/
theorem Qsq_vec3Coords (β : ℝ) (p : Vec3 ℝ) :
    Qsq β (vec3Coords p) = ellipsoidSq β p := by
  rcases p with ⟨a, b, c⟩
  simp only [Qsq, vec3Coords, ellipsoidSq]

/-- 坐标形式的场分量就是原电场对应的分量。 -/
theorem fieldComponent_vec3Coords (β k : ℝ) (p : Vec3 ℝ) :
    fieldComponent β k (fun q : Coords3 => q.1) (vec3Coords p) = (movingElectricAt β k p).x := by
  rcases p with ⟨a, b, c⟩
  simp only [fieldComponent, movingElectricComponent, movingElectricAt, vec3Coords, Qsq,
    ellipsoidSq]


/-- 坐标形式的完整电场（三个分量）。 -/
noncomputable def fieldCoords (β k : ℝ) (q : Coords3) : Coords3 :=
  (fieldComponent β k (fun q : Coords3 => q.1) q,
   fieldComponent β k (fun q : Coords3 => q.2.1) q,
   fieldComponent β k (fun q : Coords3 => q.2.2) q)

/-- 完整电场在 `{0 < Qsq}` 上是 C¹。 -/
theorem contDiffOn_fieldCoords (β k : ℝ) :
    ContDiffOn ℝ 1 (fieldCoords β k) {q | 0 < Qsq β q} := by
  unfold fieldCoords
  rw [contDiffOn_prod_iff]
  refine ⟨contDiffOn_fieldComponent β k (by fun_prop), ?_⟩
  rw [contDiffOn_prod_iff]
  exact ⟨contDiffOn_fieldComponent β k (by fun_prop),
    contDiffOn_fieldComponent β k (by fun_prop)⟩

/-- 完整电场在 `{0 < Qsq}` 上连续。 -/
theorem continuousOn_fieldCoords (β k : ℝ) :
    ContinuousOn (fieldCoords β k) {q | 0 < Qsq β q} :=
  (contDiffOn_fieldCoords β k).continuousOn

/-- 在 `{0 < Qsq}` 的每一点，电场都有 Fréchet 导数 `fderiv`。 -/
theorem hasFDerivAt_fieldCoords (β k : ℝ) {q : Coords3} (hq : 0 < Qsq β q) :
    HasFDerivAt (fieldCoords β k) (fderiv ℝ (fieldCoords β k) q) q := by
  have hs : IsOpen {q : Coords3 | 0 < Qsq β q} :=
    isOpen_lt continuous_const (contDiff_Qsq β).continuous
  have hmem : {q : Coords3 | 0 < Qsq β q} ∈ nhds q := hs.mem_nhds hq
  have hct : ContDiffWithinAt ℝ 1 (fieldCoords β k) {q : Coords3 | 0 < Qsq β q} q :=
    contDiffOn_fieldCoords β k q hq
  have hd : DifferentiableWithinAt ℝ (fieldCoords β k)
      (insert q {q : Coords3 | 0 < Qsq β q}) q :=
    hct.differentiableWithinAt' (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hmem' : insert q {q : Coords3 | 0 < Qsq β q} ∈ nhds q := by
    have heq : insert q {q : Coords3 | 0 < Qsq β q} = {q : Coords3 | 0 < Qsq β q} := by
      ext x
      constructor
      · rintro (rfl | hx) <;> assumption
      · intro hx
        exact Or.inr hx
    rw [heq]
    exact hmem
  exact (hd.differentiableAt hmem').hasFDerivAt


/-- 坐标空间中的平移：`q + s·d`。 -/
def shiftC (q d : Coords3) (s : ℝ) : Coords3 :=
  (q.1 + d.1 * s, q.2.1 + d.2.1 * s, q.2.2 + d.2.2 * s)

/-- 关键简化：坐标形式的电场沿直线 `q + s·d` 的取值，恰是原电场沿
    `shiftedPoint` 的取值（逐分量恒等）。这条恒等式把 `movingElectricAt_directional`
    的导数结论直接搬到坐标形式上，是计算 `fderiv` 迹的入口。 -/
theorem fieldCoords_shift (β k : ℝ) (q d : Coords3) (s : ℝ) :
    fieldCoords β k (shiftC q d s) =
      vec3Coords (movingElectricAt β k (shiftedPoint (coordsVec3 q) (coordsVec3 d) s)) := by
  unfold fieldCoords fieldComponent vec3Coords movingElectricAt shiftedPoint coordsVec3
    Qsq ellipsoidSq shiftC movingElectricComponent
  rfl

end ZhangUnifiedField
