import NuclearFieldChecks
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ZhangUnifiedField

/-- Inward radial force coefficient of a static attractive Yukawa model.
    Its range parameter μ is the reciprocal screening length. -/
noncomputable def yukawaRadialForce (coupling μ r : ℝ) : ℝ :=
  -(coupling * Real.exp (-(μ * r)) * (1 + μ * r)) / r ^ 2

theorem yukawaRadialForce_nonzero {coupling μ r : ℝ}
    (hc : 0 < coupling) (hμ : 0 ≤ μ) (hr : 0 < r) :
    yukawaRadialForce coupling μ r ≠ 0 := by
  have hfactor : 0 < 1 + μ * r :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ hr.le)
  exact div_ne_zero
    (neg_ne_zero.mpr (ne_of_gt (mul_pos (mul_pos hc (Real.exp_pos _)) hfactor)))
    (pow_ne_zero _ (ne_of_gt hr))

/-- With tangential motion at a positive radius, the Chapter 9 ansatz
    has no radial component. A scalar force conversion cannot make it
    equal a nonzero radial Yukawa force. -/
theorem nuclear_tangential_differs_from_yukawa {D : Vec3 ℝ}
    {G m coupling μ r tangentialSpeed : ℝ} (conversion : ℝ)
    (hc : 0 < coupling) (hμ : 0 ≤ μ) (hr : 0 < r)
    (h : NuclearFieldHypothesis D G m r 0 ⟨r, 0, 0⟩ ⟨0, tangentialSpeed, 0⟩) :
    scale conversion D ≠ ⟨yukawaRadialForce coupling μ r, 0, 0⟩ := by
  intro equality
  rw [nuclear_hypothesis_constant_radius h] at equality
  have coordinate := congrArg Vec3.x equality
  simp only [scale, mul_zero] at coordinate
  exact yukawaRadialForce_nonzero hc hμ hr coordinate.symm

end ZhangUnifiedField
