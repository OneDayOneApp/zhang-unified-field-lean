import Vec3Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

namespace ZhangUnifiedField

/-- Moving-case momentum from the cover equations of Zhang's seventh edition. -/
noncomputable def movingMomentum (m : ℝ → ℝ) (C v : ℝ → Vec3 ℝ) (t : ℝ) :
    Vec3 ℝ :=
  scale (m t) (sub (C t) (v t))

/-- The coordinate form of
    m' C - m' v + m C' - m v' in §5.2 of the seventh edition.
    The primes are derivatives at the same time. -/
noncomputable def movingMomentumRate (m dm : ℝ) (C v dC dv : Vec3 ℝ) : Vec3 ℝ where
  x := dm * C.x - dm * v.x + m * dC.x - m * dv.x
  y := dm * C.y - dm * v.y + m * dC.y - m * dv.y
  z := dm * C.z - dm * v.z + m * dC.z - m * dv.z

/-- Product rule for the momentum formula, with each varying quantity explicit. -/
theorem movingMomentum_hasDerivAt {m : ℝ → ℝ} {C v : ℝ → Vec3 ℝ}
    {dm t : ℝ} {dC dv : Vec3 ℝ}
    (hm : HasDerivAt m dm t) (hC : HasVec3DerivAt C dC t)
    (hv : HasVec3DerivAt v dv t) :
    HasVec3DerivAt (movingMomentum m C v)
      (movingMomentumRate (m t) dm (C t) (v t) dC dv) t := by
  rcases hC with ⟨hCx, hCy, hCz⟩
  rcases hv with ⟨hvx, hvy, hvz⟩
  have productRule {f g : ℝ → ℝ} {df dg : ℝ}
      (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
      HasDerivAt (fun s => m s * (f s - g s))
        (dm * f t - dm * g t + m t * df - m t * dg) t := by
    have coefficient :
        dm * f t - dm * g t + m t * df - m t * dg =
          dm * (f t - g t) + m t * (df - dg) := by ring
    rw [coefficient]
    exact hm.mul (HasDerivAt.sub hf hg)
  exact ⟨productRule hCx hvx, productRule hCy hvy, productRule hCz hvz⟩

end ZhangUnifiedField
