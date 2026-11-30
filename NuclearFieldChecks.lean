import GravityCalculus

namespace ZhangUnifiedField

/-- Chapter 9's proposed identification, at a point away from the origin.
    This is an additional model assumption relating an independent field
    to the derivative calculated in GravityCalculus. -/
def NuclearFieldHypothesis (D : Vec3 ℝ) (G m : ℝ) (r dr : ℝ) (x dx : Vec3 ℝ) : Prop :=
  D = gravityTrajectoryRate G m r dr x dx

/-- At a stationary trajectory with zero radial rate, the proposed field vanishes. -/
theorem nuclear_hypothesis_at_rest {D : Vec3 ℝ} {G m r : ℝ} {x : Vec3 ℝ}
    (h : NuclearFieldHypothesis D G m r 0 x ⟨0, 0, 0⟩) :
    D = ⟨0, 0, 0⟩ := by
  unfold NuclearFieldHypothesis at h
  rw [h]
  simp only [gravityTrajectoryRate, scale, sub]
  congr 1 <;> grind

/-- At constant radius, the proposed field is proportional to velocity. -/
theorem nuclear_hypothesis_constant_radius {D : Vec3 ℝ} {G m r : ℝ} {x dx : Vec3 ℝ}
    (h : NuclearFieldHypothesis D G m r 0 x dx) :
    D = scale (-(G * m) / r ^ 3) dx := by
  unfold NuclearFieldHypothesis at h
  rw [h]
  cases dx
  simp only [gravityTrajectoryRate, scale, sub]
  congr 1 <;> grind

end ZhangUnifiedField
