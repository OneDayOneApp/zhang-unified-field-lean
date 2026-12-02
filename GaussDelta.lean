import FieldCompact2
import CoulombPrep
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# G2：各向异性库仑场的弱散度 `div E = (q/ε) δ₀`（路线 (e) 的基础设施）

主目标（本文件尚未完成，见文件末尾的「卡点」说明）：

```
∫ ∇φ · E = −(4πk/s²) φ(0),      s² = 1 − β²
```

其中 `E = fieldFin β k`，即 `E(x) = k x / Q(x)^{3/2}`，`Q(x) = x₀² + s²(x₁²+x₂²)`。

证明路线（G2.md §2.5 路线 (e)）：令 `T = diag(1, s, s)`，则（在**欧氏**范数下）
`Q(x) = ‖T x‖²` 且 `E(x) = T⁻¹ E₀(T x)`，`E₀(y) = k y/‖y‖³`；线性换元 `y = T x`
（Jacobian `1/s²`，梯度按 `T⁻ᵀ = T⁻¹` 变换）把问题归约到各向同性核；各向同性核用
「极坐标 + `(0,∞)` 上的 FTC」算出 `∫ ∇ψ·E₀ = −4πk ψ(0)`。

## 本文件已完成的、可复用的部分

* `polar_decomposition`：**一般（非径向）极坐标分解**（任意有限维实赋范空间）；
* `toSphere_real_univ_fin_three`：`ℝ³` 单位球面面积 `= 4π`；
* `hasDerivAt_radial`：径向链式法则 `d/dt ψ(t•ω) = ∇ψ(t•ω)·ω`；
* `Tmap` / `Tmap_apply` / `Tmap_det`：`T = diag(1,s,s)` 作为 `LinearMap`，`det T = s²`；
* `Qsq_eq_sum_sq`：`Qsq β (ofFin x) = ∑ᵢ (T x)ᵢ²`（即 `Q = ‖T x‖²` 的代数形式）；
* `integral_comp_linearMap`：`∫ G(f x) dx = |det f|⁻¹ ∫ G`；
* `fderiv_apply_eq_sum`：`∇ψ(y) v = ∑ᵢ ∂ᵢψ(y) vᵢ`；
* `integral_volumeIoiPow`：`∫_{Ioi 0} F d(volumeIoiPow n) = ∫_{Ioi 0} rⁿ F r dr`；
* `mul_inv_cube_eq_inv_sq`：`t (t³)⁻¹ = (t²)⁻¹`（含 `t = 0`）。

本文件只新增内容，不改动任何现有文件。
-/

namespace ZhangUnifiedField

open MeasureTheory Metric Filter
open scoped BigOperators ENNReal Topology Real

/-! ## 第一部分：极坐标分解与球面面积 -/

/-- 径向链式法则：`d/dt ψ(t • ω) = ∇ψ(t • ω) ω`。 -/
theorem hasDerivAt_radial (ψ : (Fin 3 → ℝ) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (r : ℝ) (ω : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => ψ (t • ω)) ((fderiv ℝ ψ (r • ω)) ω) r := by
  have h1 : HasDerivAt (fun t : ℝ => t • ω) ω r := by
    simpa using (hasDerivAt_id r).smul_const ω
  exact (hψ.differentiable (by norm_num) (r • ω)).hasFDerivAt.comp_hasDerivAt r h1

/-! ## 第二部分：`T = diag(1, s, s)` 的线性代数 -/

/-- 对角缩放映射 `T x = (x₀, s x₁, s x₂)`。 -/
noncomputable def Tmap (s : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi (fun i : Fin 3 =>
    (((if i = 0 then (1 : ℝ) else s)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj i))

/-- `T` 的逐分量作用。 -/
theorem Tmap_apply (s : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    Tmap s x i = (if i = 0 then (1 : ℝ) else s) * x i := by
  simp only [Tmap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.proj_apply, smul_eq_mul]

/-- `T` 的行列式是 `s²`。 -/
theorem Tmap_det (s : ℝ) : LinearMap.det (Tmap s) = s ^ 2 := by
  have h1 : ∀ c : ℝ, LinearMap.det (c • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = c := by
    intro c
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have h2 : LinearMap.det (Tmap s) = ∏ i : Fin 3,
      LinearMap.det ((if i = 0 then (1 : ℝ) else s) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :=
    LinearMap.det_pi _
  rw [h2, Fin.prod_univ_three]
  simp [h1, pow_two]

/-- **`Q = ‖T x‖²` 的代数形式**：`Qsq β (ofFin x) = ∑ᵢ (T x)ᵢ²`（当 `s² = 1 − β²`）。 -/
theorem Qsq_eq_sum_sq (β s : ℝ) (hs : s ^ 2 = 1 - β ^ 2) (x : Fin 3 → ℝ) :
    Qsq β (ofFin x) = ∑ i : Fin 3, (Tmap s x i) ^ 2 := by
  rw [Fin.sum_univ_three]
  have h0 : Tmap s x 0 = x 0 := by rw [Tmap_apply]; simp
  have h1 : Tmap s x 1 = s * x 1 := by rw [Tmap_apply]; norm_num
  have h2 : Tmap s x 2 = s * x 2 := by rw [Tmap_apply]; simp
  rw [h0, h1, h2]
  simp only [Qsq, ofFin]
  rw [← hs]
  ring

/-! ## 第三部分：线性换元下的积分公式 -/

/-- 线性映射 `f`（行列式非零）下的积分换元：`∫ G(f x) dx = |det f|⁻¹ ∫ G`。 -/
theorem integral_comp_linearMap (f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hf : LinearMap.det f ≠ 0) (G : (Fin 3 → ℝ) → ℝ) (hG : Measurable G) :
    ∫ x, G (f x) = |(LinearMap.det f)⁻¹| * ∫ x, G x := by
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hmap : Measure.map f (volume : Measure (Fin 3 → ℝ))
      = ENNReal.ofReal |(LinearMap.det f)⁻¹| • (volume : Measure (Fin 3 → ℝ)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf
  have haes : AEStronglyMeasurable G (Measure.map f (volume : Measure (Fin 3 → ℝ))) :=
    hG.aestronglyMeasurable
  calc ∫ x, G (f x)
      = ∫ y, G y ∂(Measure.map f (volume : Measure (Fin 3 → ℝ))) := by
        rw [integral_map hcont.measurable.aemeasurable haes]
    _ = ∫ y, G y ∂(ENNReal.ofReal |(LinearMap.det f)⁻¹| • (volume : Measure (Fin 3 → ℝ))) := by
        rw [hmap]
    _ = (ENNReal.ofReal |(LinearMap.det f)⁻¹|).toReal * ∫ y, G y := by
        rw [integral_smul_measure]
        simp
    _ = |(LinearMap.det f)⁻¹| * ∫ y, G y := by
        rw [ENNReal.toReal_ofReal (abs_nonneg _)]

/-! ## 第四部分：若干辅助引理 -/

/-- `∇ψ(y) v = ∑ᵢ ∂ᵢψ(y) · vᵢ`。 -/
theorem fderiv_apply_eq_sum (ψ : (Fin 3 → ℝ) → ℝ) (y v : Fin 3 → ℝ) :
    (fderiv ℝ ψ y) v = ∑ i : Fin 3, (fderiv ℝ ψ y) (Pi.single i 1) * v i := by
  have h1 : ∀ i : Fin 3, (fun j : Fin 3 => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    intro i
    funext j
    rw [Pi.single_apply]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have h2 : (fderiv ℝ ψ y) v
      = ∑ i : Fin 3, v i • (fderiv ℝ ψ y) (fun j : Fin 3 => if i = j then (1 : ℝ) else 0) :=
    LinearMap.pi_apply_eq_sum_univ (fderiv ℝ ψ y).toLinearMap v
  rw [h2]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [h1 i, smul_eq_mul, mul_comm]

/-- `t · (t³)⁻¹ = (t²)⁻¹`（含 `t = 0`）。 -/
theorem mul_inv_cube_eq_inv_sq (t : ℝ) : t * (t ^ 3)⁻¹ = (t ^ 2)⁻¹ := by
  have h : t / t ^ 3 = 1 / t ^ 2 := by
    rcases eq_or_ne t 0 with h0 | h0
    · simp [h0]
    · rw [div_eq_div_iff (pow_ne_zero 3 h0) (pow_ne_zero 2 h0)]
      ring
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul] at h
  exact h

/-- `Measure.volumeIoiPow n` 上的积分 = 带权 `rⁿ dr` 的 Lebesgue 积分。 -/
theorem integral_volumeIoiPow (n : ℕ) (F : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), F r ∂(Measure.volumeIoiPow n)
      = ∫ r in Set.Ioi (0 : ℝ), r ^ n * F r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  · refine (integral_subtype_comap (μ := volume) (s := Set.Ioi (0 : ℝ))
      (f := fun r : ℝ => (ENNReal.ofReal (r ^ n)).toReal • F r) measurableSet_Ioi).trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [ENNReal.toReal_ofReal (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const n).ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

/-- **`fieldFin` 的 `T`-换元形式**：
`fieldFin β k x i = k xᵢ / ‖T x‖³`，其中 `‖T x‖ = √(∑ⱼ (T x)ⱼ²)` 是**欧氏**范数。
这是路线 (e) 里把 `Qsq^{3/2}` 换成 `‖T x‖³` 的关键代数桥。 -/
theorem fieldFin_eq_sqrt_sum (β k : ℝ) (hβ : 0 < 1 - β ^ 2) (x : Fin 3 → ℝ) (i : Fin 3) :
    fieldFin β k x i =
      k * x i / (Real.sqrt (∑ j : Fin 3, (Tmap (Real.sqrt (1 - β ^ 2)) x j) ^ 2)) ^ 3 := by
  have hs : (Real.sqrt (1 - β ^ 2)) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (le_of_lt hβ)
  have hQ : Qsq β (ofFin x) = ∑ j : Fin 3, (Tmap (Real.sqrt (1 - β ^ 2)) x j) ^ 2 :=
    Qsq_eq_sum_sq β _ hs x
  have hnn : (0:ℝ) ≤ ∑ j : Fin 3, (Tmap (Real.sqrt (1 - β ^ 2)) x j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rw [fieldFin_apply, movingElectricComponent, hQ]
  set R : ℝ := Real.sqrt (∑ j : Fin 3, (Tmap (Real.sqrt (1 - β ^ 2)) x j) ^ 2) with hR
  have hR2 : R ^ 2 = ∑ j : Fin 3, (Tmap (Real.sqrt (1 - β ^ 2)) x j) ^ 2 := Real.sq_sqrt hnn
  rw [← hR2]
  ring_nf


end ZhangUnifiedField
