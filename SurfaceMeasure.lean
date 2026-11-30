import EllipsoidFlux
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# 椭球曲面测度与换元定理（P2-11 的 (a) 全收尾）

`EllipsoidFlux` 把通量写成"法向分量 × 面积因子"的面积分，但仍写在参考球测度上。
本文件把面积因子真正装成一个测度，并证明换元定理。

**设计选择**：曲面测度放在坐标三元组 `ℝ × ℝ × ℝ` 上（标准乘积 Borel 空间），
而不是给 `Vec3 ℝ` 加自定义可测结构。这样

* 参数映射 `q ↦ (s·q₁, q₂, q₃)` 是连续映射，可测性由连续性直接得到；
* 面积因子是坐标的连续函数，可测性同样由连续性得到；
* 不需要任何全局类型类实例，也不会污染其它模块。

主定理 `integral_ellipsoidSurfaceMeasure` 只剩两条真正的假设：
参数化 `u` 的坐标可测、被积函数 `g` 可测。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 坐标三元组。 -/
abbrev Coords3 := ℝ × ℝ × ℝ

/-- 三元组到 `Vec3 ℝ`。 -/
def coordsVec3 (q : Coords3) : Vec3 ℝ := ⟨q.1, q.2.1, q.2.2⟩

/-- `Vec3 ℝ` 到三元组。 -/
def vec3Coords (v : Vec3 ℝ) : Coords3 := (v.x, v.y, v.z)

@[simp] theorem vec3Coords_coordsVec3 (q : Coords3) : vec3Coords (coordsVec3 q) = q := by
  rcases q with ⟨a, b, c⟩
  rfl

@[simp] theorem coordsVec3_vec3Coords (v : Vec3 ℝ) : coordsVec3 (vec3Coords v) = v := by
  rcases v with ⟨a, b, c⟩
  rfl

/-- 椭球参数化在坐标上的作用：`(x, y, z) ↦ (s·x, y, z)`。 -/
def ellipsoidMap (s : ℝ) (q : Coords3) : Coords3 :=
  (s * q.1, q.2.1, q.2.2)

@[simp] theorem ellipsoidMap_comp_vec3Coords (s : ℝ) (v : Vec3 ℝ) :
    ellipsoidMap s (vec3Coords v) = vec3Coords (chargeEllipsoidPoint s v) := by
  rcases v with ⟨a, b, c⟩
  rfl

/-- 参数映射连续，因此可测。 -/
theorem continuous_ellipsoidMap (s : ℝ) : Continuous (ellipsoidMap s) := by
  unfold ellipsoidMap
  fun_prop

theorem measurable_ellipsoidMap (s : ℝ) : Measurable (ellipsoidMap s) :=
  (continuous_ellipsoidMap s).measurable

/-- 面积因子非负。 -/
theorem areaFactor_nonneg (s r : ℝ) (u : Vec3 ℝ) : 0 ≤ areaFactor s r u :=
  Real.sqrt_nonneg _

/-- 面积因子在坐标上的显式形式。 -/
theorem areaFactor_coords (s r : ℝ) (q : Coords3) :
    areaFactor s r (coordsVec3 q) =
      Real.sqrt ((q.1 / r) ^ 2 + (s * q.2.1 / r) ^ 2 + (s * q.2.2 / r) ^ 2) := by
  simp only [areaFactor, chargeEllipsoidAreaVector, normSq, dot, coordsVec3]
  ring_nf

/-- 面积因子作为坐标的函数可测（它是连续函数）。 -/
theorem measurable_areaFactor_coords (s r : ℝ) :
    Measurable (fun q : Coords3 => areaFactor s r (coordsVec3 q)) := by
  have hcont : Continuous (fun q : Coords3 =>
      Real.sqrt ((q.1 / r) ^ 2 + (s * q.2.1 / r) ^ 2 + (s * q.2.2 / r) ^ 2)) := by
    fun_prop
  have hfun : (fun q : Coords3 => areaFactor s r (coordsVec3 q)) =
      (fun q : Coords3 =>
        Real.sqrt ((q.1 / r) ^ 2 + (s * q.2.1 / r) ^ 2 + (s * q.2.2 / r) ^ 2)) := by
    funext q
    exact areaFactor_coords s r q
  rw [hfun]
  exact hcont.measurable

/-- 面积因子提升为 `ENNReal` 后可测。 -/
theorem measurable_areaFactor_ennreal {S : Type*} [MeasurableSpace S]
    (s r : ℝ) (u : S → Vec3 ℝ) (hu : Measurable fun p => vec3Coords (u p)) :
    Measurable (fun p => ENNReal.ofReal (areaFactor s r (u p))) :=
  (Measurable.ennreal_ofReal ((measurable_areaFactor_coords s r).comp hu))

/-- 椭球曲面测度：参考球测度按面积因子加权后沿参数化推前，
    落在坐标三元组上。 -/
noncomputable def ellipsoidSurfaceMeasure {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (s r : ℝ) : Measure Coords3 :=
  (μ.withDensity (fun p => ENNReal.ofReal (areaFactor s r (u p)))).map
    (fun p => vec3Coords (chargeEllipsoidPoint s (u p)))

/-- 换元定理：曲面测度上的积分等于参考球测度上带面积因子的积分。 -/
theorem integral_ellipsoidSurfaceMeasure {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] (u : S → Vec3 ℝ)
    (hu : Measurable fun p => vec3Coords (u p)) (s r : ℝ)
    (g : Coords3 → ℝ) (hg : Measurable g) :
    (∫ X, g X ∂ellipsoidSurfaceMeasure μ u s r) =
      ∫ p, areaFactor s r (u p) * g (vec3Coords (chargeEllipsoidPoint s (u p))) ∂μ := by
  have hΦ : Measurable (fun p => vec3Coords (chargeEllipsoidPoint s (u p))) := by
    have h : (fun p => vec3Coords (chargeEllipsoidPoint s (u p))) =
        fun p => ellipsoidMap s (vec3Coords (u p)) := by
      funext p
      exact (ellipsoidMap_comp_vec3Coords s (u p)).symm
    rw [h]
    exact (measurable_ellipsoidMap s).comp hu
  have hdens : Measurable (fun p => ENNReal.ofReal (areaFactor s r (u p))) :=
    measurable_areaFactor_ennreal s r u hu
  simp only [ellipsoidSurfaceMeasure]
  rw [integral_map hΦ.aemeasurable hg.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  show (ENNReal.ofReal (areaFactor s r (u p))).toReal •
      g (vec3Coords (chargeEllipsoidPoint s (u p))) =
    areaFactor s r (u p) * g (vec3Coords (chargeEllipsoidPoint s (u p)))
  rw [ENNReal.toReal_ofReal (areaFactor_nonneg s r (u p)), smul_eq_mul]

end ZhangUnifiedField
