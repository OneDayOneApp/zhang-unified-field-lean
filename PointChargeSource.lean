import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ZhangUnifiedField

abbrev LabEvent := ℝ × (ℝ × (ℝ × ℝ))

/-- Worldline of the uniformly moving point charge from §10.1, in laboratory
    coordinates, with the speed of light set to one. -/
def chargeWorldline (x₀ y₀ z₀ β t : ℝ) : LabEvent :=
  (t, x₀ + β * t, y₀, z₀)

/-- The spatial charge Dirac source acts by evaluation at the worldline.
    Its longitudinal current is the same evaluation with coefficient qβ. -/
def chargeSourceAction (q x₀ y₀ z₀ β t : ℝ) (φ : LabEvent → ℝ) : ℝ :=
  q * φ (chargeWorldline x₀ y₀ z₀ β t)

private theorem chargeWorldline_hasDerivAt (x₀ y₀ z₀ β t : ℝ) :
    HasDerivAt (chargeWorldline x₀ y₀ z₀ β) (1, β, 0, 0) t := by
  have hx : HasDerivAt (fun s => x₀ + β * s) β t := by
    simpa using (((hasDerivAt_id t).const_mul β).const_add x₀)
  exact (hasDerivAt_id t).prodMk
    (hx.prodMk ((hasDerivAt_const t y₀).prodMk (hasDerivAt_const t z₀)))

/-- Pairing ρ with ∂ₜφ and j with ∂ₓφ gives the boundary term from the
    continuity equation. The two coordinate derivatives are evaluated on
    the charge worldline. -/
theorem moving_charge_weak_continuity_boundary
    (q x₀ y₀ z₀ β a b : ℝ) (φ : LabEvent → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ t in a..b,
      chargeSourceAction q x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (1, 0, 0, 0)) +
      chargeSourceAction (q * β) x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (0, 1, 0, 0))) =
      chargeSourceAction q x₀ y₀ z₀ β b φ -
      chargeSourceAction q x₀ y₀ z₀ β a φ := by
  let worldline := chargeWorldline x₀ y₀ z₀ β
  let tangent : LabEvent := (1, β, 0, 0)
  have hsplit (t : ℝ) :
      q * fderiv ℝ φ (worldline t) tangent =
        chargeSourceAction q x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (1, 0, 0, 0)) +
        chargeSourceAction (q * β) x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (0, 1, 0, 0)) := by
    have he : tangent = (1, 0, 0, 0) + β • ((0, 1, 0, 0) : LabEvent) := by
      simp [tangent]
    simp only [he, map_add, map_smul, smul_eq_mul, chargeSourceAction, worldline,
      mul_add, mul_assoc]
  have hworld : Continuous worldline :=
    continuous_iff_continuousAt.mpr (fun t =>
      (chargeWorldline_hasDerivAt x₀ y₀ z₀ β t).continuousAt)
  have hrate : Continuous (fun t => q * fderiv ℝ φ (worldline t) tangent) :=
    continuous_const.mul ((hφ.continuous_fderiv_apply one_ne_zero).comp
      (hworld.prodMk continuous_const))
  have hderiv (t : ℝ) : HasDerivAt (fun s => chargeSourceAction q x₀ y₀ z₀ β s φ)
      (q * fderiv ℝ φ (worldline t) tangent) t :=
    (HasFDerivAt.comp_hasDerivAt t
      (hφ.differentiable one_ne_zero (worldline t)).hasFDerivAt
      (chargeWorldline_hasDerivAt x₀ y₀ z₀ β t)).const_mul q
  simpa only [hsplit] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hrate.intervalIntegrable a b)

/-- The weak continuity identity for tests vanishing at the time endpoints. -/
theorem moving_charge_weak_continuity
    (q x₀ y₀ z₀ β a b : ℝ) (φ : LabEvent → ℝ) (hφ : ContDiff ℝ 1 φ)
    (ha : φ (chargeWorldline x₀ y₀ z₀ β a) = 0)
    (hb : φ (chargeWorldline x₀ y₀ z₀ β b) = 0) :
    (∫ t in a..b,
      chargeSourceAction q x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (1, 0, 0, 0)) +
      chargeSourceAction (q * β) x₀ y₀ z₀ β t (fun p => fderiv ℝ φ p (0, 1, 0, 0))) = 0 := by
  rw [moving_charge_weak_continuity_boundary q x₀ y₀ z₀ β a b φ hφ]
  simp [chargeSourceAction, ha, hb]

end ZhangUnifiedField
