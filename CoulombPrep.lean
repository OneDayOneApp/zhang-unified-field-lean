/-
CoulombPrep.lean

三步预备引理（G2 路线 (e)，见 `G2.md` §5）：

1. `polar_decomposition` / `polar_decomposition_fin_three` —— 极坐标分解；
2. `toSphere_real_univ_fin_three` —— `ℝ³` 单位球面总面积 `= 4π`；
3. `radial_ftc` —— 紧支撑 `C¹` 函数的径向 FTC：`∫_{r>0} ψ'(r) dr = -ψ(0)`。

本文件不改动任何既有文件，仅作新引理储备。
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace ZhangUnifiedField

noncomputable section

open MeasureTheory Measure Metric
open scoped ENNReal Topology Real

/-! ## 1. 极坐标分解 -/

/-- 极坐标分解（一般版本）：`{0}ᶜ` 上的积分 = `∫_{Sⁿ⁻¹} ∫_0^∞ h(r•ω) r^{n−1} dr dω`。

`r^{n−1} dr` 已经被 `Measure.volumeIoiPow (finrank − 1)` 打包进测度里；
即 `volumeIoiPow n` 是 `(0, ∞)` 上密度为 `r ↦ r ^ n` 的测度。

第三步 `integral_prod` 需要一个 `Integrable` 前提（在 M3 里由「`φ` 紧支撑 +
`E` 局部可积」给出）。 -/
theorem polar_decomposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : E → G)
    (hg : Integrable (fun y : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        h ((y.2 : ℝ) • (y.1 : E)))
      (μ.toSphere.prod (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1)))) :
    ∫ x : ({0}ᶜ : Set E), h x ∂(μ.comap (Subtype.val)) =
      ∫ ω : Metric.sphere (0 : E) 1,
        ∫ r : Set.Ioi (0 : ℝ), h ((r : ℝ) • (ω : E))
          ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))
          ∂(μ.toSphere) := by
  have hmp : MeasurePreserving (⇑(homeomorphUnitSphereProd E))
      (μ.comap (Subtype.val))
      (μ.toSphere.prod (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
    MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd μ
  have hgc : ∀ x : ({0}ᶜ : Set E),
      h x = h (((homeomorphUnitSphereProd E) x).2.1 • (((homeomorphUnitSphereProd E) x).1.1)) := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : (↑x : E) ≠ 0 := x.2
    have hx : ‖(↑x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  calc ∫ x : ({0}ᶜ : Set E), h x ∂(μ.comap (Subtype.val))
      = ∫ x : ({0}ᶜ : Set E),
          h (((homeomorphUnitSphereProd E) x).2.1 • (((homeomorphUnitSphereProd E) x).1.1))
          ∂(μ.comap (Subtype.val)) :=
        integral_congr_ae (Filter.Eventually.of_forall hgc)
    _ = ∫ y : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
          h ((y.2 : ℝ) • (y.1 : E))
          ∂(μ.toSphere.prod (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
        hmp.integral_comp (Homeomorph.measurableEmbedding _)
          (fun y : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) => h ((y.2 : ℝ) • (y.1 : E)))
    _ = ∫ ω : Metric.sphere (0 : E) 1,
          ∫ r : Set.Ioi (0 : ℝ), h ((r : ℝ) • (ω : E))
            ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))
          ∂(μ.toSphere) := by
        rw [integral_prod _ hg]

/-- 极坐标分解的 `Fin 3 → ℝ` 特例（`f : (Fin 3 → ℝ) → ℝ`）：
`∫_{x ≠ 0} f x dx = ∫_{ω ∈ S²} ∫_{r > 0} f (r • ω) r^2 dr dω`
（`r^2 dr` 已包含在 `volumeIoiPow 2` 中）。

⚠️ 注意：在 `Fin 3 → ℝ` 这个拼写下，`volume` 取的是 `MeasureSpace.pi`（乘积测度），
范数是 `Pi` 的 **sup 范数**，所以这里的 "`S²`"、`r` 都是 sup 范数意义下的
（球是立方体，`volume (ball 0 1) = 8` 而非 `4π/3`），**不能**与
`EuclideanSpace.volume_ball_fin_three` / `toSphere_real_univ_fin_three` 混用。
要做欧氏 `ℝ³` 的计算请用下一条 `polar_decomposition_euclidean`。 -/
theorem polar_decomposition_fin_three (f : (Fin 3 → ℝ) → ℝ)
    (hf : Integrable (fun y : Metric.sphere (0 : (Fin 3 → ℝ)) 1 × Set.Ioi (0 : ℝ) =>
        f ((y.2 : ℝ) • (y.1 : Fin 3 → ℝ)))
      ((volume : Measure (Fin 3 → ℝ)).toSphere.prod
        (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (Fin 3 → ℝ) - 1)))) :
    ∫ x : ({0}ᶜ : Set (Fin 3 → ℝ)), f x ∂((volume : Measure (Fin 3 → ℝ)).comap (Subtype.val)) =
      ∫ ω : Metric.sphere (0 : (Fin 3 → ℝ)) 1,
        ∫ r : Set.Ioi (0 : ℝ), f ((r : ℝ) • (ω : Fin 3 → ℝ))
          ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (Fin 3 → ℝ) - 1))
          ∂((volume : Measure (Fin 3 → ℝ)).toSphere) :=
  polar_decomposition (volume : Measure (Fin 3 → ℝ)) f hf

/-- 极坐标分解的欧氏 `ℝ³` 版本（`EuclideanSpace ℝ (Fin 3)`，即物理 `ℝ³`）。
这里的 `volume` 是标准 Lebesgue 测度（`measureSpaceOfInnerProductSpace`），
单位球体积 `4π/3`、单位球面面积 `4π`，可直接与 `toSphere_real_univ_fin_three` 配合。 -/
theorem polar_decomposition_euclidean (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : Integrable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Ioi (0 : ℝ) =>
        f ((y.2 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 3))))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
        (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1)))) :
    ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        f x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (Subtype.val)) =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∫ r : Set.Ioi (0 : ℝ), f ((r : ℝ) • (ω : EuclideanSpace ℝ (Fin 3)))
          ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  polar_decomposition (volume : Measure (EuclideanSpace ℝ (Fin 3))) f hf

/-- 极坐标分解的**全空间**版本（不需要 `h 0 = 0`）：`{0}` 是 `μ`-零测集，
故 `∫ x, h x ∂μ = ∫_{Sⁿ⁻¹} ∫_0^∞ h(r•ω) r^{n−1} dr dω`。 -/
theorem polar_decomposition_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [NullSingletonClass μ]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : E → G)
    (hg : Integrable (fun y : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        h ((y.2 : ℝ) • (y.1 : E)))
      (μ.toSphere.prod (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1)))) :
    ∫ x, h x ∂μ =
      ∫ ω : Metric.sphere (0 : E) 1,
        ∫ r : Set.Ioi (0 : ℝ), h ((r : ℝ) • (ω : E))
          ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))
          ∂(μ.toSphere) := by
  calc ∫ x, h x ∂μ
      = ∫ x in ({0}ᶜ : Set E), h x ∂μ := by
        rw [restrict_compl_singleton (μ := μ) 0]
    _ = ∫ x : ({0}ᶜ : Set E), h x ∂(μ.comap (Subtype.val)) := by
        rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl h]
    _ = ∫ ω : Metric.sphere (0 : E) 1,
          ∫ r : Set.Ioi (0 : ℝ), h ((r : ℝ) • (ω : E))
            ∂(MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1))
            ∂(μ.toSphere) :=
        polar_decomposition μ h hg

/-- `Measure.measurePreserving_homeomorphUnitSphereProd` 在 `E = Fin 3 → ℝ` 上的实例化：
`{0}ᶜ ≃ₜ S² × (0, ∞)` 把 `volume`（拉回到 `{0}ᶜ`）推到 `volume.toSphere ⊗ r² dr` 上。 -/
theorem measurePreserving_homeomorphUnitSphereProd_fin_three :
    MeasurePreserving (⇑(homeomorphUnitSphereProd (Fin 3 → ℝ)))
      ((volume : Measure (Fin 3 → ℝ)).comap (Subtype.val))
      ((volume : Measure (Fin 3 → ℝ)).toSphere.prod
        (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ (Fin 3 → ℝ) - 1))) :=
  MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Fin 3 → ℝ))

/-! ## 2. `S²` 的面积 = `4π` -/

/-- `ℝ³` 中单位球面（`volume.toSphere`）的总面积是 `4 * π`。 -/
theorem toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  rw [MeasureTheory.Measure.toSphere_real_apply_univ]      -- = finrank * vol(unit ball)
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
      (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [MeasureTheory.Measure.real, EuclideanSpace.volume_ball_fin_three]  -- = ofReal (π*4/3)
    have hpos : (0 : ℝ) ≤ Real.pi * 4 / 3 := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos]
    norm_num
    ring
  rw [h]
  have hf : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℕ) : ℝ) = 3 := by
    rw [finrank_euclideanSpace]; simp
  rw [hf]; ring

/-- 上一条的 `ENNReal` 版本：`volume.toSphere univ = ofReal (4π)`。 -/
theorem toSphere_apply_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ
      = ENNReal.ofReal (4 * Real.pi) := by
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ ≠ ⊤ :=
    (measure_lt_top _ _).ne
  rw [← ENNReal.ofReal_toReal hne, ← MeasureTheory.Measure.real,
    toSphere_real_univ_fin_three]

/-! ## 3. 径向 FTC -/

/-- 紧支撑 `C¹` 函数在 `(0, ∞)` 上的导数积分：`∫_{r>0} ψ'(r) dr = -ψ(0)`。

这是「径向分部积分」的核心一步：内层 `∫_0^∞ ∂_r ψ(rω) r² dr` 通过 `∫ r²·(d/dr)[ψ]/`
处理时需要它。一般 `b` 版本（`∫_{r>b} ψ' = -ψ(b)`）由 Mathlib
`HasCompactSupport.integral_Ioi_deriv_eq` 直接给出。 -/
theorem radial_ftc (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) :
    ∫ r in Set.Ioi (0 : ℝ), deriv ψ r = -ψ 0 :=
  hK.integral_Ioi_deriv_eq hψ 0

/-- `radial_ftc` 的任意基点版本（`b` 可为负）。 -/
theorem radial_ftc' (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) (b : ℝ) :
    ∫ r in Set.Ioi b, deriv ψ r = -ψ b :=
  hK.integral_Ioi_deriv_eq hψ b

end

end ZhangUnifiedField
