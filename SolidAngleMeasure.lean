import UnifiedField
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace ZhangUnifiedField

variable {S : Type*} [MeasurableSpace S]

/-- An angular density that is constant almost everywhere equals total count
    divided by the total solid angle. The angular measure is supplied. -/
theorem uniform_angular_density_average (μ : Measure S) (density : S → ℝ) (ρ : ℝ)
    (uniform : density =ᵐ[μ] fun _ => ρ) (nonzero : μ.real Set.univ ≠ 0) :
    (∫ p, density p ∂μ) / μ.real Set.univ = ρ := by
  rw [integral_congr_ae uniform, integral_const, smul_eq_mul]
  grind

/-- Sphere flux in the surface-measure model. The geometry assumptions specify
    the squared radius of each point and the total surface area. -/
theorem gravity_sphere_integral (μ : Measure S) (x : S → Vec3 ℝ) (G m r fullAngle : ℝ)
    (hr : r ≠ 0) (sphere : ∀ p, normSq (x p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (gravity G m r (x p)) (scale (1 / r) (x p)) ∂μ) =
      -(fullAngle * G * m) := by
  have constant : (fun p => dot (gravity G m r (x p)) (scale (1 / r) (x p))) =ᵐ[μ]
      (fun _ => -(G * m) / r ^ 2) :=
    Filter.Eventually.of_forall (fun p => gravity_radial G m r (x p) hr (sphere p))
  rw [integral_congr_ae constant, integral_const, smul_eq_mul, area]
  grind

end ZhangUnifiedField
