import MovingChargeFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 椭球参数化的面积元（P2-11 的几何核心）

`moving_charge_ellipsoid_flux` 用的是"参考球面积测度 + 余因子面积向量"的积分模型。
本文件证明这个模型不是任意约定，而是**参数化椭球的真实面积元**：

* `sphere_cross`：参考球参数化的两个切向量叉积等于 `r·sinθ` 乘位置矢量；
* `ellipsoid_cross`：经线性映射 `diag(s,1,1)` 之后，叉积等于 `r·sinθ` 乘
  **余因子向量** `⟨u.x, s·u.y, s·u.z⟩`；
* `area_scaling`：于是椭球的面积元 = 参考球面积元 × `(‖余因子向量‖/r)²`；
* `chargeEllipsoidAreaVector_eq`：工程里已有的 `chargeEllipsoidAreaVector` 正是
  余因子向量除以 r，所以它与面积缩放因子逐点一致。

这一步把"余因子面积向量"从定义提升为几何事实。仍未完成的是把它组装成测度
（推前测度 / 面积公式）、以及随后的分部积分与边界极限。
-/

namespace ZhangUnifiedField

/-- 参考球（半径 `r`）的球面参数化。 -/
noncomputable def sphereParam (r θ φ : ℝ) : Vec3 ℝ :=
  ⟨r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ⟩

/-- 对 θ 的切向量。 -/
noncomputable def tangentTheta (r θ φ : ℝ) : Vec3 ℝ :=
  ⟨r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)⟩

/-- 对 φ 的切向量。 -/
noncomputable def tangentPhi (r θ φ : ℝ) : Vec3 ℝ :=
  ⟨-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0⟩

/-- 余因子向量：`diag(s,1,1)` 的余因子作用在 `u` 上，即 `⟨u.x, s·u.y, s·u.z⟩`。 -/
noncomputable def cofactorVector (s : ℝ) (u : Vec3 ℝ) : Vec3 ℝ :=
  ⟨u.x, s * u.y, s * u.z⟩

/-- 余因子向量与已有的 `chargeEllipsoidAreaVector` 只差一个 `1/r`。 -/
theorem chargeEllipsoidAreaVector_eq (s r : ℝ) (u : Vec3 ℝ) (hr : r ≠ 0) :
    chargeEllipsoidAreaVector s r u = scale (1 / r) (cofactorVector s u) := by
  simp only [chargeEllipsoidAreaVector, cofactorVector, scale]
  congr 1 <;> field_simp

/-- 参考球：两个切向量的叉积是 `r·sinθ` 倍的位置矢量。 -/
theorem sphere_cross (r θ φ : ℝ) :
    cross (tangentTheta r θ φ) (tangentPhi r θ φ) =
      scale (r * Real.sin θ) (sphereParam r θ φ) := by
  simp only [cross, scale, tangentTheta, tangentPhi, sphereParam, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · linear_combination (r ^ 2 * Real.cos θ * Real.sin θ) * Real.sin_sq_add_cos_sq φ

/-- 经 `diag(s,1,1)` 之后，叉积等于 `r·sinθ` 倍的**余因子向量**。 -/
theorem ellipsoid_cross (s r θ φ : ℝ) :
    cross (chargeEllipsoidPoint s (tangentTheta r θ φ))
        (chargeEllipsoidPoint s (tangentPhi r θ φ)) =
      scale (r * Real.sin θ) (cofactorVector s (sphereParam r θ φ)) := by
  simp only [cross, scale, chargeEllipsoidPoint, cofactorVector, tangentTheta, tangentPhi,
    sphereParam, Vec3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · linear_combination (s * (r ^ 2 * Real.cos θ * Real.sin θ)) * Real.sin_sq_add_cos_sq φ

/-- 参考球位置矢量的模平方是 `r²`。 -/
theorem normSq_sphereParam (r θ φ : ℝ) : normSq (sphereParam r θ φ) = r ^ 2 := by
  simp only [sphereParam, normSq, dot]
  linear_combination
    (r ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq φ +
      r ^ 2 * Real.sin_sq_add_cos_sq θ

/-- 椭球面积元的模平方：`(r·sinθ)²` 乘余因子向量的模平方。 -/
theorem ellipsoid_area_normSq (s r θ φ : ℝ) :
    normSq (cross (chargeEllipsoidPoint s (tangentTheta r θ φ))
        (chargeEllipsoidPoint s (tangentPhi r θ φ))) =
      (r * Real.sin θ) ^ 2 * normSq (cofactorVector s (sphereParam r θ φ)) := by
  rw [ellipsoid_cross, normSq_scale]

/-- 参考球面积元的模平方：`(r·sinθ)²·r²`。 -/
theorem sphere_area_normSq (r θ φ : ℝ) :
    normSq (cross (tangentTheta r θ φ) (tangentPhi r θ φ)) =
      (r * Real.sin θ) ^ 2 * r ^ 2 := by
  rw [sphere_cross, normSq_scale, normSq_sphereParam]

/-- 面积缩放：椭球面积元 = 参考球面积元 × `(‖余因子向量‖/r)²`。
    这正是工程里 `chargeEllipsoidAreaVector` 的模平方。 -/
theorem area_scaling (s r θ φ : ℝ) (hr : r ≠ 0) :
    normSq (cross (chargeEllipsoidPoint s (tangentTheta r θ φ))
        (chargeEllipsoidPoint s (tangentPhi r θ φ))) =
      normSq (cross (tangentTheta r θ φ) (tangentPhi r θ φ)) *
        (normSq (cofactorVector s (sphereParam r θ φ)) / r ^ 2) := by
  rw [ellipsoid_area_normSq, sphere_area_normSq]
  field_simp [hr]

end ZhangUnifiedField
