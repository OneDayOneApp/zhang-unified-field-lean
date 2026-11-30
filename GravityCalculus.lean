import Vec3Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ZhangUnifiedField

/-- The component formula obtained by differentiating the fixed-mass
    gravitational field. Chapter 9 proposes interpreting this as a nuclear field. -/
noncomputable def gravityTrajectoryRate (G m r dr : ℝ) (x dx : Vec3 ℝ) : Vec3 ℝ :=
  scale (-(G * m) / r ^ 3) (sub dx (scale (3 * dr / r) x))

/-- Mathematical derivative underlying the Chapter 9 conjecture. The scalar
    radius function and its derivative are supplied explicitly. -/
theorem gravityTrajectory_hasDerivAt (G m : ℝ)
    {r : ℝ → ℝ} {x : ℝ → Vec3 ℝ} {dr t : ℝ} {dx : Vec3 ℝ}
    (hr : HasDerivAt r dr t) (hx : HasVec3DerivAt x dx t) (hne : r t ≠ 0) :
    HasVec3DerivAt (fun s => gravity G m (r s) (x s))
      (gravityTrajectoryRate G m (r t) dr (x t) dx) t := by
  rcases hx with ⟨hxx, hxy, hxz⟩
  have component {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df t) :
      HasDerivAt (fun s => (-(G * m) / r s ^ 3) * f s)
        ((-(G * m) / r t ^ 3) * (df - (3 * dr / r t) * f t)) t := by
    have hpow : HasDerivAt (fun s => r s ^ 3) (3 * r t ^ 2 * dr) t := by
      simpa using hr.fun_pow 3
    have hquot := (hf.fun_div hpow (pow_ne_zero 3 hne)).const_mul (-(G * m))
    have hfun : (fun s => -(G * m) * (f s / r s ^ 3)) =
        (fun s => (-(G * m) / r s ^ 3) * f s) := by
      funext s
      simp only [div_eq_mul_inv]
      ring
    have hrate :
        -(G * m) * ((df * r t ^ 3 - f t * (3 * r t ^ 2 * dr)) / (r t ^ 3) ^ 2) =
          (-(G * m) / r t ^ 3) * (df - (3 * dr / r t) * f t) := by
      field_simp [hne]
    rw [hfun, hrate] at hquot
    exact hquot
  exact ⟨component hxx, component hxy, component hxz⟩

/-- Euclidean radius of a position vector in three-dimensional real space. -/
noncomputable def euclideanRadius (x : Vec3 ℝ) : ℝ :=
  Real.sqrt (normSq x)

theorem euclideanRadius_hasDerivAt {x : ℝ → Vec3 ℝ} {t : ℝ} {dx : Vec3 ℝ}
    (hx : HasVec3DerivAt x dx t) (hpos : 0 < normSq (x t)) :
    HasDerivAt (fun s => euclideanRadius (x s))
      (dot (x t) dx / euclideanRadius (x t)) t := by
  rcases hx with ⟨hxx, hxy, hxz⟩
  have square {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df t) :
      HasDerivAt (fun s => f s * f s) (2 * f t * df) t := by
    simpa [pow_two] using hf.fun_pow 2
  have coefficient :
      2 * dot (x t) dx =
        2 * (x t).x * dx.x + 2 * (x t).y * dx.y + 2 * (x t).z * dx.z := by
    unfold dot
    ring
  have hn : HasDerivAt (fun s => normSq (x s)) (2 * dot (x t) dx) t := by
    have coordinates : (fun s => normSq (x s)) =
        ((fun s => (x s).x * (x s).x) + (fun s => (x s).y * (x s).y)) +
          (fun s => (x s).z * (x s).z) := by
      funext s
      simp only [normSq, dot, Pi.add_apply]
    rw [coefficient, coordinates]
    exact ((square hxx).add (square hxy)).add (square hxz)
  have radius_ne : euclideanRadius (x t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hpos)
  have rate : (2 * dot (x t) dx) / (2 * euclideanRadius (x t)) =
      dot (x t) dx / euclideanRadius (x t) := by
    field_simp [radius_ne]
  rw [← rate]
  exact hn.sqrt (ne_of_gt hpos)

/-- The Chapter 9 derivative with the radius determined by the trajectory. -/
theorem gravityEuclidean_hasDerivAt (G m : ℝ)
    {x : ℝ → Vec3 ℝ} {t : ℝ} {dx : Vec3 ℝ}
    (hx : HasVec3DerivAt x dx t) (hpos : 0 < normSq (x t)) :
    HasVec3DerivAt (fun s => gravity G m (euclideanRadius (x s)) (x s))
      (gravityTrajectoryRate G m (euclideanRadius (x t))
        (dot (x t) dx / euclideanRadius (x t)) (x t) dx) t :=
  gravityTrajectory_hasDerivAt G m (euclideanRadius_hasDerivAt hx hpos) hx
    (ne_of_gt (Real.sqrt_pos_of_pos hpos))

end ZhangUnifiedField
