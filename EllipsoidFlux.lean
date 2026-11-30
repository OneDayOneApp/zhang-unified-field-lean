import EllipsoidArea
import MovingChargeFlux

/-!
# 面积因子导出通量（P2-11 半程标记）

`EllipsoidArea` 证明了参数化椭球的面积元由余因子向量给出。本文件把它接回通量定理：

* `areaFactor`：余因子面积向量的模长，即面积元相对参考球面积元的缩放因子；
* `ellipsoidUnitNormal`：归一化的余因子向量，即椭球在该点的单位外法向；
* `areaFactor_sq_cofactor`：`areaFactor² = ‖余因子向量‖²/r²`，与 `area_scaling` 同源；
* `flux_integrand_eq`：`E·面积向量 = (E·n) · areaFactor`；
* `flux_as_surface_integral`：把已有的通量积分逐点改写成面积分
  `∫ (E·n) · areaFactor dμ`；
* `moving_charge_surface_flux`：于是**电通量作为面积分等于 `q/ε`**。

这一步没有引入推前测度：面积分仍写在参考球测度上，只是被积函数变成了
"法向分量 × 面积因子"的标准面积分形式。剩下的缺口（面积公式的可测性包装、
挖奇点后的分部积分、边界极限）仍留在 P2-11。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 面积因子：余因子面积向量的模长。 -/
noncomputable def areaFactor (s r : ℝ) (u : Vec3 ℝ) : ℝ :=
  Real.sqrt (normSq (chargeEllipsoidAreaVector s r u))

/-- 椭球在该参数点的单位外法向。 -/
noncomputable def ellipsoidUnitNormal (s r : ℝ) (u : Vec3 ℝ) : Vec3 ℝ :=
  scale (1 / areaFactor s r u) (chargeEllipsoidAreaVector s r u)

/-- `normSq` 非负。 -/
theorem normSq_nonneg (v : Vec3 ℝ) : 0 ≤ normSq v := by
  have hx : 0 ≤ v.x * v.x := mul_self_nonneg v.x
  have hy : 0 ≤ v.y * v.y := mul_self_nonneg v.y
  have hz : 0 ≤ v.z * v.z := mul_self_nonneg v.z
  simp only [normSq, dot]
  linarith

/-- 面积因子的平方就是面积向量的模平方。 -/
theorem areaFactor_sq (s r : ℝ) (u : Vec3 ℝ) :
    areaFactor s r u ^ 2 = normSq (chargeEllipsoidAreaVector s r u) :=
  Real.sq_sqrt (normSq_nonneg _)

/-- 面积因子与 EllipsoidArea 的余因子向量一致：`areaFactor² = ‖余因子向量‖²/r²`。 -/
theorem areaFactor_sq_cofactor (s r : ℝ) (u : Vec3 ℝ) (hr : r ≠ 0) :
    areaFactor s r u ^ 2 = normSq (cofactorVector s u) / r ^ 2 := by
  rw [areaFactor_sq, chargeEllipsoidAreaVector_eq s r u hr, normSq_scale]
  field_simp [hr]

/-- 面积向量非零：球面点非零且 `s, r > 0` 时模平方严格为正。 -/
theorem normSq_chargeEllipsoidAreaVector_pos (s r : ℝ) {u : Vec3 ℝ}
    (hs : 0 < s) (hr : 0 < r) (hu : normSq u = r ^ 2) :
    0 < normSq (chargeEllipsoidAreaVector s r u) := by
  have hsum : normSq (chargeEllipsoidAreaVector s r u) =
      (u.x ^ 2 + s ^ 2 * (u.y ^ 2 + u.z ^ 2)) / r ^ 2 := by
    simp only [chargeEllipsoidAreaVector, normSq, dot]
    field_simp
    ring
  rw [hsum]
  have hsumU : u.x ^ 2 + u.y ^ 2 + u.z ^ 2 = r ^ 2 := by
    rw [← hu]
    simp only [normSq, dot]
    ring
  have hposU : 0 < u.x ^ 2 + u.y ^ 2 + u.z ^ 2 := by
    rw [hsumU]
    positivity
  have hnum : 0 < u.x ^ 2 + s ^ 2 * (u.y ^ 2 + u.z ^ 2) := by
    by_cases hx : u.x ^ 2 = 0
    · have hyz : 0 < u.y ^ 2 + u.z ^ 2 := by nlinarith
      have : 0 < s ^ 2 * (u.y ^ 2 + u.z ^ 2) := mul_pos (by positivity) hyz
      nlinarith
    · have hxpos : 0 < u.x ^ 2 := lt_of_le_of_ne (sq_nonneg u.x) (Ne.symm hx)
      nlinarith [mul_nonneg (sq_nonneg s) (add_nonneg (sq_nonneg u.y) (sq_nonneg u.z))]
  exact div_pos hnum (pow_pos hr 2)

/-- 面积因子非零。 -/
theorem areaFactor_ne_zero (s r : ℝ) {u : Vec3 ℝ}
    (hs : 0 < s) (hr : 0 < r) (hu : normSq u = r ^ 2) :
    areaFactor s r u ≠ 0 :=
  ne_of_gt (Real.sqrt_pos_of_pos (normSq_chargeEllipsoidAreaVector_pos s r hs hr hu))

/-- 先缩放 `1/a` 再乘 `a` 等于原向量。 -/
theorem scale_inv_scale (s r : ℝ) (u : Vec3 ℝ) (h : areaFactor s r u ≠ 0)
    (v : Vec3 ℝ) :
    scale (areaFactor s r u) (scale (1 / areaFactor s r u) v) = v := by
  rcases v with ⟨a, b, c⟩
  simp only [scale, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [h]

/-- 面积向量 = 面积因子 × 单位法向。 -/
theorem areaVector_eq_areaFactor_smul_normal (s r : ℝ) (u : Vec3 ℝ)
    (h : areaFactor s r u ≠ 0) :
    chargeEllipsoidAreaVector s r u = scale (areaFactor s r u) (ellipsoidUnitNormal s r u) := by
  simpa only [ellipsoidUnitNormal] using
    (scale_inv_scale s r u h (chargeEllipsoidAreaVector s r u)).symm

/-- 通量被积函数 = 法向分量 × 面积因子。 -/
theorem flux_integrand_eq (s r : ℝ) (u : Vec3 ℝ) (E : Vec3 ℝ)
    (hne : areaFactor s r u ≠ 0) :
    dot E (chargeEllipsoidAreaVector s r u) =
      dot E (ellipsoidUnitNormal s r u) * areaFactor s r u := by
  rw [areaVector_eq_areaFactor_smul_normal s r u hne]
  simp only [dot, scale]
  ring

/-- 通量积分改写成标准面积分形式：`∫ (E·n) · areaFactor dμ`。 -/
theorem flux_as_surface_integral {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (β k s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (sphere : ∀ p, normSq (u p) = r ^ 2) :
    (∫ p, dot (movingElectricAt β k (chargeEllipsoidPoint s (u p)))
        (chargeEllipsoidAreaVector s r (u p)) ∂μ) =
      ∫ p, dot (movingElectricAt β k (chargeEllipsoidPoint s (u p)))
        (ellipsoidUnitNormal s r (u p)) * areaFactor s r (u p) ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  exact flux_integrand_eq s r (u p) (movingElectricAt β k (chargeEllipsoidPoint s (u p)))
    (areaFactor_ne_zero s r hs hr (sphere p))

/-- 电通量作为面积分等于 `q/ε`。 -/
theorem moving_charge_surface_flux {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (β q ε fullAngle s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hβ : s ^ 2 = 1 - β ^ 2) (hε : ε ≠ 0) (hΩ : fullAngle ≠ 0)
    (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    let k := q * s ^ 2 / (fullAngle * ε)
    (∫ p, dot (movingElectricAt β k (chargeEllipsoidPoint s (u p)))
      (ellipsoidUnitNormal s r (u p)) * areaFactor s r (u p) ∂μ) = q / ε := by
  dsimp only
  rw [← flux_as_surface_integral μ u β _ s r hs hr sphere]
  exact (moving_charge_ellipsoid_flux μ u β q ε fullAngle s r hs hr hβ hε hΩ sphere area).1

end ZhangUnifiedField
