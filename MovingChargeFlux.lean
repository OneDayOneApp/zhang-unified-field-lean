import MovingFieldCalculus
import SolidAngleMeasure

open MeasureTheory

namespace ZhangUnifiedField

/-- Map from a reference sphere to an ellipsoid with the x direction
    contracted by s. -/
noncomputable def chargeEllipsoidPoint (s : ℝ) (u : Vec3 ℝ) : Vec3 ℝ :=
  ⟨s * u.x, u.y, u.z⟩

/-- Cofactor of diag(s,1,1) applied to the sphere's outward normal.
    This area vector is used with the reference sphere's surface measure. -/
noncomputable def chargeEllipsoidAreaVector (s r : ℝ) (u : Vec3 ℝ) : Vec3 ℝ :=
  ⟨u.x / r, s * (u.y / r), s * (u.z / r)⟩

theorem moving_electric_ellipsoid_normal (β k s r : ℝ) (u : Vec3 ℝ)
    (hs : 0 < s) (hr : 0 < r) (hβ : s ^ 2 = 1 - β ^ 2)
    (hu : normSq u = r ^ 2) :
    dot (movingElectricAt β k (chargeEllipsoidPoint s u))
      (chargeEllipsoidAreaVector s r u) = k / (s ^ 2 * r ^ 2) := by
  have hQ : ellipsoidSq β (chargeEllipsoidPoint s u) = (s * r) ^ 2 := by
    calc
      _ = s ^ 2 * normSq u := by
        unfold ellipsoidSq
        rw [← hβ]
        simp only [chargeEllipsoidPoint, normSq, dot]
        ring
      _ = _ := by rw [hu]; ring
  have hroot : Real.sqrt ((s * r) ^ 2) = s * r :=
    Real.sqrt_sq (mul_pos hs hr).le
  have hdot :
      dot (movingElectricAt β k (chargeEllipsoidPoint s u))
        (chargeEllipsoidAreaVector s r u) =
      (k * s) * normSq u / (((s * r) ^ 2 * (s * r)) * r) := by
    have expandedQ : ellipsoidSq β ⟨s * u.x, u.y, u.z⟩ = (s * r) ^ 2 := hQ
    simp only [dot, movingElectricAt, movingElectricComponent,
      chargeEllipsoidPoint, chargeEllipsoidAreaVector, normSq, expandedQ, hroot]
    field_simp [ne_of_gt hs, ne_of_gt hr]
  rw [hdot, hu]
  field_simp [ne_of_gt hs, ne_of_gt hr]

theorem moving_magnetic_ellipsoid_normal (β k s r : ℝ) (u : Vec3 ℝ) :
    dot (movingMagneticAt β k (chargeEllipsoidPoint s u))
      (chargeEllipsoidAreaVector s r u) = 0 := by
  simp only [dot, movingMagneticAt, cross, movingElectricAt, movingElectricComponent,
    chargeEllipsoidPoint, chargeEllipsoidAreaVector]
  ring

/-- Electric and magnetic flux in the reference-sphere integral model.
    Supplying k = q s² / (fullAngle ε) gives electric flux q / ε. -/
theorem moving_charge_ellipsoid_flux {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (β q ε fullAngle s r : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hβ : s ^ 2 = 1 - β ^ 2)
    (hε : ε ≠ 0) (hΩ : fullAngle ≠ 0)
    (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    let k := q * s ^ 2 / (fullAngle * ε)
    (∫ p, dot (movingElectricAt β k (chargeEllipsoidPoint s (u p)))
        (chargeEllipsoidAreaVector s r (u p)) ∂μ) = q / ε ∧
    (∫ p, dot (movingMagneticAt β k (chargeEllipsoidPoint s (u p)))
        (chargeEllipsoidAreaVector s r (u p)) ∂μ) = 0 := by
  dsimp only
  constructor
  · rw [integral_congr_ae (Filter.Eventually.of_forall
        (fun p => moving_electric_ellipsoid_normal β _ s r (u p) hs hr hβ (sphere p))),
      integral_const, smul_eq_mul, area]
    field_simp [ne_of_gt hs, ne_of_gt hr, hε, hΩ]
  · simp only [moving_magnetic_ellipsoid_normal, integral_zero]

end ZhangUnifiedField
