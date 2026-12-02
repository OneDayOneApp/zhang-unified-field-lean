/-
CoulombEuclid.lean

G2 路线 (e) 的**各向同性库仑核**一步：在欧氏 `ℝ³`（`EuclideanSpace ℝ (Fin 3)`）上

```
∫ y, ∇ψ(y) · (y / ‖y‖³) = -4π ψ(0)
```

证明：极坐标分解 + 径向链式法则 + `(0,∞)` 上的 FTC。

四个 `import`：前三个为任务指定；第四个
`Mathlib.Analysis.SpecialFunctions.Pow.Integral` 提供
`MeasureTheory.locallyIntegrable_of_norm_le_rpow`（核 `yᵢ/‖y‖³` 的局部可积性），
它不在前三个 import 的传递闭包内。

本文件只新增内容，不改动任何既有文件。
-/
import CoulombPrep
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

namespace ZhangUnifiedField

noncomputable section

open MeasureTheory Measure Metric
open scoped ENNReal Topology Real BigOperators

/-- 欧氏 `ℝ³` 中按 `single` 基展开：`v = ∑ᵢ vᵢ • eᵢ`。 -/
theorem eq_sum_smul_single_euclid (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ i, v i • EuclideanSpace.single i 1 := by
  ext j
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- 欧氏 `ℝ³` 的坐标与数乘交换：`(r • ω)ᵢ = r * ωᵢ`。 -/
theorem smul_apply_euclid (r : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (r • ω) i = r * ω i := by
  simp

/-- 欧氏 `ℝ³` 上的坐标展开：`L v = ∑ᵢ L eᵢ * vᵢ`。 -/
theorem fderiv_apply_eq_sum_euclid (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    L v = ∑ i, L (EuclideanSpace.single i 1) * v i := by
  conv_lhs => rw [eq_sum_smul_single_euclid v]
  simp [smul_eq_mul, mul_comm]

/-- 单位向量方向的数乘保持范数：`‖r • ω‖ = r`（`r ≥ 0`，`‖ω‖ = 1`）。 -/
theorem norm_smul_of_norm_eq_one_euclid {ω : EuclideanSpace ℝ (Fin 3)} (hω : ‖ω‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) : ‖r • ω‖ = r := by
  rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr]

/-! ## 第二部分：径向链式法则与紧支撑 -/

/-- 径向链式法则（欧氏版）：`d/dt ψ(t • ω) = ∇ψ(t • ω) ω`。 -/
theorem hasDerivAt_radial_euclid (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (r : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => ψ (t • ω)) ((fderiv ℝ ψ (r • ω)) ω) r := by
  have h1 : HasDerivAt (fun t : ℝ => t • ω) ω r := by
    simpa using (hasDerivAt_id r).smul_const ω
  exact (hψ.differentiable (by norm_num) (r • ω)).hasFDerivAt.comp_hasDerivAt r h1

/-- 径向限制仍是 `C¹`：`t ↦ ψ(t • ω)`。 -/
theorem contDiff_radial_euclid (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ 1 (fun t : ℝ => ψ (t • ω)) := by
  have h1 : ContDiff ℝ 1 (fun t : ℝ => t • ω) := by
    have h : ContDiff ℝ 1 (⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ω) :
        ℝ → EuclideanSpace ℝ (Fin 3)) :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ω).contDiff (n := 1)
    have heq : (⇑(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ω) : ℝ → EuclideanSpace ℝ (Fin 3))
        = fun t : ℝ => t • ω := by
      funext t
      rw [ContinuousLinearMap.smulRight_apply]
      simp
    rwa [heq] at h
  have h := hψ.comp h1
  have heq : (ψ ∘ fun t : ℝ => t • ω) = fun t : ℝ => ψ (t • ω) := by
    funext t
    simp
  rwa [heq] at h

/-- 径向限制仍有紧支撑：`t ↦ ψ(t • ω)`，其中 `‖ω‖ = 1`。 -/
theorem hasCompactSupport_radial_euclid (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hK : HasCompactSupport ψ) {ω : EuclideanSpace ℝ (Fin 3)} (hω : ‖ω‖ = 1) :
    HasCompactSupport (fun t : ℝ => ψ (t • ω)) := by
  obtain ⟨M, hM⟩ := hK.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  have hclosed : IsClosed {t : ℝ | t • ω ∈ tsupport ψ} :=
    (isClosed_tsupport ψ).preimage (by fun_prop : Continuous fun t : ℝ => t • ω)
  have hsub : tsupport (fun t : ℝ => ψ (t • ω)) ⊆ {t : ℝ | t • ω ∈ tsupport ψ} := by
    apply closure_minimal _ hclosed
    intro t ht
    by_contra h
    exact ht (image_eq_zero_of_notMem_tsupport h)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ) M) (isClosed_tsupport _) ?_
  intro t ht
  have h1 : t • ω ∈ tsupport ψ := hsub ht
  have h2 : t • ω ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) M := hM h1
  rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
  rwa [norm_smul, hω, mul_one] at h2

/-! ## 第三部分：`(0,∞)` 上的加权积分 -/

/-- `Measure.volumeIoiPow n` 上的积分 = 带权 `rⁿ dr` 的 Lebesgue 积分。 -/
theorem integral_volumeIoiPow_euclid (n : ℕ) (F : ℝ → ℝ) :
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

/-! ## 第四部分：库仑核配对的局部可积性 -/

/-- `t · (t³)⁻¹ = (t²)⁻¹`（含 `t = 0`）。 -/
theorem mul_inv_cube_eq_inv_sq_euclid (t : ℝ) : t * (t ^ 3)⁻¹ = (t ^ 2)⁻¹ := by
  have h : t / t ^ 3 = 1 / t ^ 2 := by
    rcases eq_or_ne t 0 with h0 | h0
    · simp [h0]
    · rw [div_eq_div_iff (pow_ne_zero 3 h0) (pow_ne_zero 2 h0)]
      ring
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul] at h
  exact h

/-- 坐标核的范数估计：`‖yᵢ / ‖y‖³‖ ≤ ‖y‖⁻²`。 -/
theorem norm_coord_div_norm_cube_le (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ‖y i / ‖y‖ ^ 3‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
  have hi : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
  rcases eq_or_ne ‖y‖ 0 with h0 | h0
  · rw [h0]
    simp
  · have hy0 : (0 : ℝ) < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h3 : (0 : ℝ) < ‖y‖ ^ 3 := pow_pos hy0 3
    have hi' : |y i| ≤ ‖y‖ := by rwa [Real.norm_eq_abs] at hi
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h3.le]
    calc |y i| / ‖y‖ ^ 3 ≤ ‖y‖ / ‖y‖ ^ 3 := div_le_div_of_nonneg_right hi' h3.le
      _ = (‖y‖ ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv_cube_eq_inv_sq_euclid]
      _ = ‖y‖ ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_two]

/-- 坐标核 `y ↦ yᵢ / ‖y‖³` 在 `ℝ³` 上局部可积。 -/
theorem locallyIntegrable_coord_div_cube (i : Fin 3) :
    LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin 3) => y i / ‖y‖ ^ 3) volume := by
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hfr : (2 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace]
    simp
    norm_num
  refine MeasureTheory.locallyIntegrable_of_norm_le_rpow hdim (C := 1) (α := 2) hfr ?_ ?_
  · filter_upwards with y
    simpa using norm_coord_div_norm_cube_le y i
  · have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) => y i / ‖y‖ ^ 3 := by
      exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i).measurable.div
        (continuous_norm.measurable.pow_const 3)
    exact hm.aestronglyMeasurable

/-! ## 第五部分：库仑核配对及其可积性 -/

/-- 库仑核配对 `F ψ y = ∇ψ(y) · y / ‖y‖³`。 -/
def coulombPairing (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ ψ y) (EuclideanSpace.single i 1) * ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)

/-- 原点处的配对值为 `0`。 -/
theorem coulombPairing_zero (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombPairing ψ 0 = 0 := by
  simp [coulombPairing]

/-- 紧支撑 `C¹` 函数的库仑核配对在全空间可积。 -/
theorem integrable_coulombPairing (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) :
    Integrable (coulombPairing ψ) volume := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 3) => fderiv ℝ ψ y :=
    hψ.continuous_fderiv (by norm_num)
  have hcs : HasCompactSupport fun y : EuclideanSpace ℝ (Fin 3) => fderiv ℝ ψ y := hK.fderiv ℝ
  have hterm : ∀ i : Fin 3, Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      (fderiv ℝ ψ y) (EuclideanSpace.single i 1) * ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)) volume := by
    intro i
    have hci : Continuous fun y : EuclideanSpace ℝ (Fin 3) =>
        (fderiv ℝ ψ y) (EuclideanSpace.single i 1) :=
      hcont.clm_apply continuous_const
    have hki : HasCompactSupport fun y : EuclideanSpace ℝ (Fin 3) =>
        (fderiv ℝ ψ y) (EuclideanSpace.single i 1) := by
      have h := hcs.comp_left (g := fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) (by simp)
      have heq : ((fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
          L (EuclideanSpace.single i 1)) ∘ fun y : EuclideanSpace ℝ (Fin 3) => fderiv ℝ ψ y)
          = fun y : EuclideanSpace ℝ (Fin 3) =>
            (fderiv ℝ ψ y) (EuclideanSpace.single i 1) := by
        funext y
        rfl
      rwa [heq] at h
    have hint := (locallyIntegrable_coord_div_cube i).integrable_smul_right_of_hasCompactSupport
      hci hki
    refine hint.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [smul_eq_mul]
    ring
  have hsum : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3,
      (fderiv ℝ ψ y) (EuclideanSpace.single i 1) * ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)) volume :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun i y => (fderiv ℝ ψ y) (EuclideanSpace.single i 1) *
        ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)) (fun i _ => hterm i)
  refine hsum.congr (Filter.Eventually.of_forall (fun y => ?_))
  simp [coulombPairing]

/-- `homeomorphUnitSphereProd` 的逆：`r • ω = x`。 -/
theorem homeomorph_smul_eq_self (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) :
    (((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))) x).2 : ℝ) •
      (((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))) x).1 :
        EuclideanSpace ℝ (Fin 3)) = ↑x := by
  rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
  have hx0 : (↑x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := x.2
  have hx : ‖(↑x : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  rw [smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- 极坐标分解所需（乘积测度上）的可积性。 -/
theorem integrable_coulombPairing_prod (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) :
    Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ) =>
        coulombPairing ψ ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
        (MeasureTheory.Measure.volumeIoiPow
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))) := by
  have hInt : Integrable (coulombPairing ψ) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    integrable_coulombPairing ψ hψ hK
  have hOn : IntegrableOn (coulombPairing ψ) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) volume :=
    hInt.integrableOn
  have hsub : Integrable (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =>
        coulombPairing ψ ↑x)
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (Subtype.val)) :=
    (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl).mp hOn
  have hiff := (MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))).integrable_comp_emb
    (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))))
    (g := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ) =>
      coulombPairing ψ ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))))
  rw [← hiff]
  refine hsub.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [Function.comp_apply]
  rw [← homeomorph_smul_eq_self]

/-! ## 第六部分：逐点恒等式与内层积分 -/

/-- 逐点恒等式：`r² · F(rω) = d/dr ψ(rω)`。 -/
theorem coulombPairing_smul_eq_deriv (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) {r : ℝ} (hr : 0 < r) {ω : EuclideanSpace ℝ (Fin 3)}
    (hω : ‖ω‖ = 1) :
    r ^ 2 * coulombPairing ψ (r • ω) = deriv (fun t : ℝ => ψ (t • ω)) r := by
  have hd : deriv (fun t : ℝ => ψ (t • ω)) r = (fderiv ℝ ψ (r • ω)) ω :=
    (hasDerivAt_radial_euclid ψ hψ r ω).deriv
  rw [hd, fderiv_apply_eq_sum_euclid]
  unfold coulombPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_apply_euclid, norm_smul_of_norm_eq_one_euclid hω hr.le]
  field_simp

/-- 内层积分：`∫_{r>0} F(rω) r² dr = -ψ(0)`。 -/
theorem integral_coulombPairing_radial (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ r : Set.Ioi (0 : ℝ),
        coulombPairing ψ ((r : ℝ) • (ω : EuclideanSpace ℝ (Fin 3)))
      ∂(MeasureTheory.Measure.volumeIoiPow
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1)) = -ψ 0 := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  rw [hfin, integral_volumeIoiPow_euclid (n := 2)
    (F := fun r : ℝ => coulombPairing ψ (r • (ω : EuclideanSpace ℝ (Fin 3))))]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun r (hr : (0:ℝ) < r) => coulombPairing_smul_eq_deriv ψ hψ hr hω)]
  simpa using radial_ftc (fun t : ℝ => ψ (t • (ω : EuclideanSpace ℝ (Fin 3))))
    (contDiff_radial_euclid ψ hψ _) (hasCompactSupport_radial_euclid ψ hK hω)

/-! ## 第七部分：主定理 -/

/-- **各向同性库仑核的弱散度**：`∫ ∇ψ(y)·y/‖y‖³ dy = -4π ψ(0)`。 -/
theorem coulomb_laplacian_euclid (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) :
    ∫ y, ∑ i : Fin 3, (fderiv ℝ ψ y) (EuclideanSpace.single i 1) *
        ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3) = -4 * Real.pi * ψ 0 := by
  have hmain : ∫ y, coulombPairing ψ y = -4 * Real.pi * ψ 0 := by
    have hprod := integrable_coulombPairing_prod ψ hψ hK
    calc ∫ y, coulombPairing ψ y
        = ∫ y in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), coulombPairing ψ y := by
          rw [restrict_compl_singleton]
      _ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), coulombPairing ψ x
            ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (Subtype.val)) := by
          rw [integral_subtype_comap
            (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 3))).compl]
      _ = ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ∫ r : Set.Ioi (0 : ℝ),
              coulombPairing ψ ((r : ℝ) • (ω : EuclideanSpace ℝ (Fin 3)))
              ∂(MeasureTheory.Measure.volumeIoiPow
                (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))
            ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
          polar_decomposition_euclidean (coulombPairing ψ) hprod
      _ = ∫ _ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (-ψ 0)
            ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
          exact integral_coulombPairing_radial ψ hψ hK ω
      _ = -4 * Real.pi * ψ 0 := by
          simp only [integral_const, toSphere_real_univ_fin_three, smul_eq_mul]
          ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3,
        (fderiv ℝ ψ y) (EuclideanSpace.single i 1) *
          ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)) = coulombPairing ψ := by
    funext y
    simp [coulombPairing]
  rw [hfun]
  exact hmain

end

end ZhangUnifiedField

/-! 同时以根命名空间的名字暴露主定理，便于直接 `#check coulomb_laplacian_euclid`。 -/
export ZhangUnifiedField (coulomb_laplacian_euclid)
