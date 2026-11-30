import UnifiedField

namespace ZhangUnifiedField

section ForceChecks

variable {K : Type} [Lean.Grind.Field K]

/-- Signed terms in §5.2, in the single frame used for C and v. -/
structure MomentumTerms (K : Type) where
  electricCandidate : Vec3 K
  magneticCandidate : Vec3 K
  nuclearCandidate : Vec3 K
  inertialCandidate : Vec3 K

def momentumTerms (m dm : K) (C v dC dv : Vec3 K) : MomentumTerms K :=
  ⟨scale dm C, scale (-dm) v, scale m dC, scale (-m) dv⟩

/-- Standard point-charge magnetic force in the same frame. -/
def magneticLorentzForce (q : K) (v B : Vec3 K) : Vec3 K :=
  scale q (cross v B)

/-- Equating the signed §5.2 magnetic term with the magnetic Lorentz force
    forces the mass rate to vanish for nonzero squared speed. -/
theorem magnetic_match_forces_mass_rate_zero (m dm q : K) (C v dC dv B : Vec3 K)
    (hv : normSq v ≠ 0)
    (hmatch : (momentumTerms m dm C v dC dv).magneticCandidate =
      magneticLorentzForce q v B) : dm = 0 := by
  have h := congrArg (fun f => dot f v) hmatch
  have lhs : dot (momentumTerms m dm C v dC dv).magneticCandidate v =
      -dm * normSq v := by
    simp only [momentumTerms, dot, scale, normSq]
    grind
  have rhs : dot (magneticLorentzForce q v B) v = 0 := by
    simp only [magneticLorentzForce, dot, scale, cross]
    grind
  rw [lhs, rhs] at h
  grind

theorem mass_terms_zero (m : K) (C v dC dv : Vec3 K) :
    (momentumTerms m 0 C v dC dv).electricCandidate = ⟨0, 0, 0⟩ ∧
    (momentumTerms m 0 C v dC dv).magneticCandidate = ⟨0, 0, 0⟩ := by
  simp only [momentumTerms, scale]
  constructor <;> congr 1 <;> grind

theorem magnetic_candidate_at_rest (m dm : K) (C dC dv : Vec3 K) :
    (momentumTerms m dm C ⟨0, 0, 0⟩ dC dv).magneticCandidate = ⟨0, 0, 0⟩ := by
  simp only [momentumTerms, scale]
  congr 1 <;> grind

/-- Given nonzero charge, matching the electric term fixes every coordinate
    of the electric field. This is a condition on the independent field. -/
theorem electric_match_iff (m dm q : K) (C v dC dv E : Vec3 K) (hq : q ≠ 0) :
    (momentumTerms m dm C v dC dv).electricCandidate = scale q E ↔
      E = scale (dm / q) C := by
  constructor
  · intro h
    have hx := congrArg Vec3.x h
    have hy := congrArg Vec3.y h
    have hz := congrArg Vec3.z h
    simp only [momentumTerms, scale] at hx hy hz
    cases E
    simp only [scale] at *
    congr 1 <;> grind
  · rintro rfl
    simp only [momentumTerms, scale]
    congr 1 <;> grind

end ForceChecks

section SolidAngle

variable {K : Type} [Lean.Grind.Field K]

/-- Two patches with independently specified line counts. A common density
    exists precisely when the counts are proportional to the solid angles. -/
theorem common_density_iff (N₁ N₂ Ω₁ Ω₂ : K) (h₁ : Ω₁ ≠ 0) :
    (∃ ρ : K, N₁ = ρ * Ω₁ ∧ N₂ = ρ * Ω₂) ↔ N₁ * Ω₂ = N₂ * Ω₁ := by
  constructor
  · rintro ⟨ρ, rfl, rfl⟩
    grind
  · intro h
    refine ⟨N₁ / Ω₁, ?_, ?_⟩ <;> grind

theorem uniform_density_eq_average (N₁ N₂ Ω₁ Ω₂ ρ : K)
    (h₁ : N₁ = ρ * Ω₁) (h₂ : N₂ = ρ * Ω₂) (ht : Ω₁ + Ω₂ ≠ 0) :
    (N₁ + N₂) / (Ω₁ + Ω₂) = ρ := by
  rw [h₁, h₂]
  grind

/-- Equal solid angles can carry different counts, so their average
    density need not describe either patch. -/
theorem total_count_does_not_imply_uniform :
    ¬ ∃ ρ : Rat, (1 : Rat) = ρ * 1 ∧ (3 : Rat) = ρ * 1 := by
  rintro ⟨ρ, h₁, h₂⟩
  grind

end SolidAngle

section Maxwell

variable {K : Type} [Lean.Grind.Field K]

/-- Spatial derivatives of normalized uniform-motion E, represented by columns.
    Coordinates are relative to the moving point. Units set c = 1.
    q = x² + (1-β²)(y²+z²), and w is the common scalar prefactor
    proportional to q^(-5/2). The derivative of the field itself is separate. -/
def movingElectricSpatial (β w x y z : K) : Vec3 (Vec3 K) :=
  let a := 1 - β ^ 2
  let q := x ^ 2 + a * (y ^ 2 + z ^ 2)
  ⟨⟨w * (q - 3 * x * x), w * (-3 * y * x), w * (-3 * z * x)⟩,
   ⟨w * (-3 * x * a * y), w * (q - 3 * y * a * y), w * (-3 * z * a * y)⟩,
   ⟨w * (-3 * x * a * z), w * (-3 * y * a * z), w * (q - 3 * z * a * z)⟩⟩

def divergenceFromColumns (D : Vec3 (Vec3 K)) : K := D.x.x + D.y.y + D.z.z

def curlFromColumns (D : Vec3 (Vec3 K)) : Vec3 K :=
  ⟨D.y.z - D.z.y, D.z.x - D.x.z, D.x.y - D.y.x⟩

/-- B = β eₓ × E, differentiated spatially with constant β. -/
def movingMagneticSpatial (β : K) (D : Vec3 (Vec3 K)) : Vec3 (Vec3 K) :=
  let v : Vec3 K := ⟨β, 0, 0⟩
  ⟨cross v D.x, cross v D.y, cross v D.z⟩

/-- Vacuum equations for the derivative arrays, using ∂ₜ = −β ∂ₓ.
    This lemma is the algebraic portion of checking the moving field. -/
theorem moving_fields_maxwell_at_derivatives (β w x y z : K) :
    let E := movingElectricSpatial β w x y z
    let B := movingMagneticSpatial β E
    divergenceFromColumns E = 0 ∧ divergenceFromColumns B = 0 ∧
      curlFromColumns E = scale β B.x ∧ curlFromColumns B = scale (-β) E.x := by
  dsimp only [movingElectricSpatial, movingMagneticSpatial, divergenceFromColumns,
    curlFromColumns, cross, scale]
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · congr 1 <;> grind
  · congr 1 <;> grind

end Maxwell

/-- A common momentum model does not fix the electromagnetic source.
    Here the same kinematic data admit two distinct electrostatic fields. -/
theorem momentum_does_not_fix_electric_source :
    let C : Vec3 Rat := ⟨1, 0, 0⟩
    let v : Vec3 Rat := ⟨0, 0, 0⟩
    MomentumModel 1 1 1 C C v ∧
      (coulombField 0 1 1 1 C).x ≠ (coulombField 1 1 1 1 C).x := by
  dsimp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

end ZhangUnifiedField
