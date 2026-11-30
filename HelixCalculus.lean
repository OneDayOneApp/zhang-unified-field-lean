import Vec3Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt

namespace ZhangUnifiedField

/-- The tangent formula in §2.2.1 is the derivative of the real helix. -/
theorem helix_hasDerivAt (origin : Vec3 ℝ) (R ω h t : ℝ) :
    HasVec3DerivAt (helix Real.sin Real.cos origin R ω h)
      (helixTangent Real.sin Real.cos R ω h t) t := by
  have phase : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_, ?_, ?_⟩
  · simpa [helix, helixTangent, mul_assoc, mul_left_comm, mul_comm] using
      (((Real.hasDerivAt_cos (ω * t)).comp t phase).const_mul R).const_add origin.x
  · simpa [helix, helixTangent, mul_assoc, mul_left_comm, mul_comm] using
      (((Real.hasDerivAt_sin (ω * t)).comp t phase).const_mul R).const_add origin.y
  · simpa [helix, helixTangent] using ((hasDerivAt_id t).const_mul h).const_add origin.z

theorem real_helix_speed_sq (R ω h t : ℝ) :
    normSq (helixTangent Real.sin Real.cos R ω h t) = (R * ω) ^ 2 + h ^ 2 :=
  helix_speed_sq Real.sin Real.cos R ω h t (Real.sin_sq_add_cos_sq (ω * t))

/-- Integral of the speed from time zero. For t ≥ 0 this is the arc length. -/
noncomputable def helixIntegratedSpeed (R ω h t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sqrt (normSq (helixTangent Real.sin Real.cos R ω h s))

theorem helix_integrated_speed (R ω h t : ℝ) :
    helixIntegratedSpeed R ω h t = t * Real.sqrt ((R * ω) ^ 2 + h ^ 2) := by
  simp only [helixIntegratedSpeed, real_helix_speed_sq, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]

theorem helix_arcLength_at_light_speed (R ω h t c : ℝ) (hc : 0 ≤ c)
    (hs : (R * ω) ^ 2 + h ^ 2 = c ^ 2) :
    helixIntegratedSpeed R ω h t = t * c := by
  rw [helix_integrated_speed, hs, Real.sqrt_sq hc]

/-- At constant light speed the chord has length ct precisely when its
    transverse displacement accounts for the full transverse travel. -/
theorem helix_chord_sq_eq_light_travel_sq_iff (origin : Vec3 ℝ) (R ω h t c : ℝ)
    (hs : (R * ω) ^ 2 + h ^ 2 = c ^ 2) :
    normSq (sub (helix Real.sin Real.cos origin R ω h t)
      (helix Real.sin Real.cos origin R ω h 0)) = (c * t) ^ 2 ↔
      2 * R ^ 2 * (1 - Real.cos (ω * t)) = (R * ω * t) ^ 2 := by
  rw [helix_displacement_sq Real.sin Real.cos origin R ω h t
    Real.sin_zero Real.cos_zero (Real.sin_sq_add_cos_sq (ω * t))]
  have travel : (c * t) ^ 2 = (R * ω * t) ^ 2 + (h * t) ^ 2 := calc
    (c * t) ^ 2 = c ^ 2 * t ^ 2 := by grind
    _ = ((R * ω) ^ 2 + h ^ 2) * t ^ 2 := by rw [hs]
    _ = _ := by grind
  rw [travel, add_right_cancel_iff]

end ZhangUnifiedField
