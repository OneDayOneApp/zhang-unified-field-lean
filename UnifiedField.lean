import Lean

set_option autoImplicit false

namespace ZhangUnifiedField

structure Vec3 (K : Type) where
  x : K
  y : K
  z : K

variable {K : Type} [Lean.Grind.CommRing K]

def dot (u v : Vec3 K) : K := u.x * v.x + u.y * v.y + u.z * v.z

def normSq (v : Vec3 K) : K := dot v v

def sub (u v : Vec3 K) : Vec3 K := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def scale (m : K) (v : Vec3 K) : Vec3 K := ⟨m * v.x, m * v.y, m * v.z⟩

/-- The cover equations of Zhang's seventh edition, using squared norms.
    C₀ and C are the rest-frame and moving-case light velocity vectors. -/
structure MomentumModel (c m₀ m : K) (C₀ C v : Vec3 K) : Prop where
  restLightSpeed : normSq C₀ = c ^ 2
  movingLightSpeed : normSq C = c ^ 2
  equalMomentumMagnitude : normSq (scale m₀ C₀) = normSq (scale m (sub C v))

theorem normSq_scale (m : K) (v : Vec3 K) :
    normSq (scale m v) = m ^ 2 * normSq v := by
  simp only [normSq, dot, scale]
  grind

theorem normSq_relative (C v : Vec3 K) :
    normSq (sub C v) = normSq C - 2 * dot C v + normSq v := by
  simp only [normSq, dot, sub]
  grind

theorem momentum_constraint {c m₀ m : K} {C₀ C v : Vec3 K}
    (h : MomentumModel c m₀ m C₀ C v) :
    m₀ ^ 2 * c ^ 2 = m ^ 2 * (c ^ 2 - 2 * dot C v + normSq v) := by
  have eq := h.equalMomentumMagnitude
  rw [normSq_scale, normSq_scale, normSq_relative, h.restLightSpeed,
    h.movingLightSpeed] at eq
  exact eq

/-- The geometric condition needed to remove the cross term in this way. -/
theorem transverse_iff (C v : Vec3 K) :
    dot (sub C v) v = 0 ↔ dot C v = normSq v := by
  have eq : dot (sub C v) v = dot C v - normSq v := by
    simp only [dot, sub, normSq]
    grind
  rw [eq]
  constructor <;> intro h <;> grind

theorem mass_relation {c m₀ m : K} {C₀ C v : Vec3 K}
    (h : MomentumModel c m₀ m C₀ C v) (ht : dot (sub C v) v = 0) :
    m₀ ^ 2 * c ^ 2 = m ^ 2 * (c ^ 2 - normSq v) := by
  have eq := momentum_constraint h
  rw [(transverse_iff C v).mp ht] at eq
  calc
    _ = m ^ 2 * (c ^ 2 - 2 * normSq v + normSq v) := eq
    _ = _ := by grind

/-- Equal light speeds and equal momentum magnitudes alone do not imply
    the simplified mass equation, even with positive masses and 0 < |v| < c. -/
theorem mass_relation_counterexample :
    let C : Vec3 Rat := ⟨3, 0, 0⟩
    let v : Vec3 Rat := ⟨1, 0, 0⟩
    MomentumModel 3 2 3 C C v ∧
      (2 : Rat) ^ 2 * 3 ^ 2 ≠ 3 ^ 2 * (3 ^ 2 - normSq v) := by
  dsimp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

/-- Section 2.2.1 of the seventh edition, with the cylinder axis along z.
    S and A stand for sine and cosine. The results below take their identities
    as explicit hypotheses so the algebra needs no analysis library. -/
def helix (S A : K → K) (origin : Vec3 K) (R ω h t : K) : Vec3 K :=
  ⟨origin.x + R * A (ω * t), origin.y + R * S (ω * t), origin.z + h * t⟩

/-- Component formula for the tangent obtained by differentiating the helix
    with the usual sine and cosine derivative rules. -/
def helixTangent (S A : K → K) (R ω h t : K) : Vec3 K :=
  ⟨-(R * ω) * S (ω * t), R * ω * A (ω * t), h⟩

theorem helix_cylinder (S A : K → K) (origin : Vec3 K) (R ω h t : K)
    (unit : S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) :
    ((helix S A origin R ω h t).x - origin.x) ^ 2 +
      ((helix S A origin R ω h t).y - origin.y) ^ 2 = R ^ 2 := by
  calc
    _ = R ^ 2 * (S (ω * t) ^ 2 + A (ω * t) ^ 2) := by
      simp only [helix]
      grind
    _ = _ := by rw [unit]; grind

theorem helix_speed_sq (S A : K → K) (R ω h t : K)
    (unit : S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) :
    normSq (helixTangent S A R ω h t) = (R * ω) ^ 2 + h ^ 2 := by
  calc
    _ = (R * ω) ^ 2 * (S (ω * t) ^ 2 + A (ω * t) ^ 2) + h ^ 2 := by
      simp only [normSq, dot, helixTangent]
      grind
    _ = _ := by rw [unit]; grind

theorem helix_light_speed_iff (S A : K → K) (R ω h t c : K)
    (unit : S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) :
    normSq (helixTangent S A R ω h t) = c ^ 2 ↔
      (R * ω) ^ 2 + h ^ 2 = c ^ 2 := by
  rw [helix_speed_sq S A R ω h t unit]

/-- Displacement from the actual starting point, rather than the cylinder axis. -/
theorem helix_displacement_sq (S A : K → K) (origin : Vec3 K) (R ω h t : K)
    (s0 : S 0 = 0) (a0 : A 0 = 1)
    (unit : S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) :
    normSq (sub (helix S A origin R ω h t) (helix S A origin R ω h 0)) =
      2 * R ^ 2 * (1 - A (ω * t)) + (h * t) ^ 2 := by
  calc
    _ = R ^ 2 * (S (ω * t) ^ 2 + A (ω * t) ^ 2 + 1 - 2 * A (ω * t)) +
        (h * t) ^ 2 := by
      have z : ω * 0 = 0 := by grind
      simp only [normSq, dot, sub, helix, z, s0, a0]
      grind
    _ = _ := by rw [unit]; grind

end ZhangUnifiedField

namespace ZhangUnifiedField

section Gravity

variable {K : Type} [Lean.Grind.Field K]

/-- Section 3.2: mass from the displacement-line count in a solid angle. -/
def geometricMass (k count solidAngle : K) : K := k * count / solidAngle

/-- Sections 3.1–3.2: inward gravitational field at displacement x, with radius r. -/
def gravity (G m r : K) (x : Vec3 K) : Vec3 K :=
  scale (-(G * m) / r ^ 3) x

theorem gravity_geometric (G k count solidAngle r : K) (x : Vec3 K)
    (hΩ : solidAngle ≠ 0) (hr : r ≠ 0) :
    gravity G (geometricMass k count solidAngle) r x =
      scale (-(G * k * count) / (solidAngle * r ^ 3)) x := by
  have h : -(G * (k * count / solidAngle)) / r ^ 3 =
      -(G * k * count) / (solidAngle * r ^ 3) := by
    grind
  simp only [gravity, geometricMass, h]

/-- Dot product with the outward radial unit vector x/r. -/
theorem gravity_radial (G m r : K) (x : Vec3 K)
    (hr : r ≠ 0) (hx : normSq x = r ^ 2) :
    dot (gravity G m r x) (scale (1 / r) x) = -(G * m) / r ^ 2 := by
  have h : dot (gravity G m r x) (scale (1 / r) x) =
      (-(G * m) / r ^ 3) * (1 / r) * normSq x := by
    simp only [dot, gravity, scale, normSq]
    grind
  rw [h, hx]
  grind

/-- Spherical flux computed as area times the constant outward component.
    The parameter fullAngle is 4π over the reals. -/
theorem gravity_spherical_flux (G m r fullAngle : K) (x : Vec3 K)
    (hr : r ≠ 0) (hx : normSq x = r ^ 2) :
    (fullAngle * r ^ 2) * dot (gravity G m r x) (scale (1 / r) x) =
      -(fullAngle * G * m) := by
  rw [gravity_radial G m r x hr hx]
  grind

/-- At total solid angle, substituting §3.2's mass formula makes the
    spherical flux proportional to the total displacement-line count. -/
theorem gravity_flux_from_count (G k count r fullAngle : K) (x : Vec3 K)
    (hr : r ≠ 0) (hΩ : fullAngle ≠ 0) (hx : normSq x = r ^ 2) :
    (fullAngle * r ^ 2) *
      dot (gravity G (geometricMass k count fullAngle) r x) (scale (1 / r) x) =
      -(G * k * count) := by
  rw [gravity_spherical_flux G _ r fullAngle x hr hx]
  unfold geometricMass
  grind

end Gravity

section Electromagnetism

variable {K : Type} [Lean.Grind.Field K]

def cross (u v : Vec3 K) : Vec3 K :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Section 10.1: electrostatic field with fullAngle = 4π. -/
def coulombField (q fullAngle ε r : K) (x : Vec3 K) : Vec3 K :=
  scale (q / (fullAngle * ε * r ^ 3)) x

/-- Chapters 8 and 10: magnetic field assigned to v and the moving-case E. -/
def magneticField (c : K) (v E : Vec3 K) : Vec3 K :=
  scale (1 / c ^ 2) (cross v E)

theorem magnetic_orthogonal (c : K) (v E : Vec3 K) :
    dot (magneticField c v E) v = 0 ∧ dot (magneticField c v E) E = 0 := by
  constructor <;> simp only [dot, magneticField, scale, cross] <;> grind

theorem magnetic_normSq (c : K) (v E : Vec3 K) :
    normSq (magneticField c v E) =
      (1 / c ^ 2) ^ 2 * (normSq v * normSq E - dot v E ^ 2) := by
  rw [magneticField, normSq_scale]
  have h : normSq (cross v E) = normSq v * normSq E - dot v E ^ 2 := by
    simp only [normSq, dot, cross]
    grind
  rw [h]

theorem magnetic_zero_of_collinear (c a : K) (v : Vec3 K) :
    magneticField c v (scale a v) = ⟨0, 0, 0⟩ := by
  simp only [magneticField, scale, cross]
  congr 1 <;> grind

theorem coulomb_spherical_flux (q fullAngle ε r : K) (x : Vec3 K)
    (hr : r ≠ 0) (hΩ : fullAngle ≠ 0) (hε : ε ≠ 0)
    (hx : normSq x = r ^ 2) :
    (fullAngle * r ^ 2) *
      dot (coulombField q fullAngle ε r x) (scale (1 / r) x) = q / ε := by
  have h : dot (coulombField q fullAngle ε r x) (scale (1 / r) x) =
      (q / (fullAngle * ε * r ^ 3)) * (1 / r) * normSq x := by
    simp only [dot, coulombField, scale, normSq]
    grind
  rw [h, hx]
  grind

end Electromagnetism

end ZhangUnifiedField

namespace ZhangUnifiedField

section Lorentz

variable {K : Type} [Lean.Grind.CommRing K]

/-- Event coordinates with time expressed in length units, ct. -/
structure Event (K : Type) where
  ct : K
  pos : Vec3 K

def intervalSq (e : Event K) : K := e.ct ^ 2 - normSq e.pos

/-- A boost along the x axis, with β = v/c and scale factor γ. -/
def boostX (β γ : K) (e : Event K) : Event K :=
  ⟨γ * (e.ct - β * e.pos.x), ⟨γ * (e.pos.x - β * e.ct), e.pos.y, e.pos.z⟩⟩

theorem boostX_preserves_interval (β γ : K) (e : Event K)
    (normalized : γ ^ 2 * (1 - β ^ 2) = 1) :
    intervalSq (boostX β γ e) = intervalSq e := by
  calc
    _ = (γ ^ 2 * (1 - β ^ 2)) * (e.ct ^ 2 - e.pos.x ^ 2) -
        e.pos.y ^ 2 - e.pos.z ^ 2 := by
      simp only [intervalSq, boostX, normSq, dot]
      grind
    _ = _ := by
      simp only [normalized, intervalSq, normSq, dot]
      grind

theorem boostX_reverse (β γ : K) (e : Event K)
    (normalized : γ ^ 2 * (1 - β ^ 2) = 1) :
    boostX (-β) γ (boostX β γ e) = e := by
  obtain ⟨ct, ⟨x, y, z⟩⟩ := e
  simp only [boostX]
  have ht : γ * (γ * (ct - β * x) - -β * (γ * (x - β * ct))) =
      (γ ^ 2 * (1 - β ^ 2)) * ct := by grind
  have hx : γ * (γ * (x - β * ct) - -β * (γ * (ct - β * x))) =
      (γ ^ 2 * (1 - β ^ 2)) * x := by grind
  rw [ht, hx, normalized]
  simp only [Lean.Grind.Semiring.one_mul]

theorem boostX_preserves_all_intervals_iff (β γ : K) :
    (∀ e : Event K, intervalSq (boostX β γ e) = intervalSq e) ↔
      γ ^ 2 * (1 - β ^ 2) = 1 := by
  constructor
  · intro all
    have h := all ⟨1, ⟨0, 0, 0⟩⟩
    simp only [intervalSq, boostX, normSq, dot] at h
    grind
  · intro normalized e
    exact boostX_preserves_interval β γ e normalized

/-- Chapter 2's longitudinal coordinate argument, stated for a linear map
    with coefficients a,b,d,e in (ct,x) coordinates. The two hypotheses
    preserve the positive and negative light-ray lines individually. -/
theorem longitudinal_light_rays_fix_shape (a b d e : K)
    (forward : a + b = d + e) (backward : a - b = -(d - e))
    (twoCancel : ∀ u : K, 2 * u = 0 → u = 0) :
    a = e ∧ b = d := by
  have ha : a - e = 0 := twoCancel (a - e) (by grind)
  have hb : b - d = 0 := twoCancel (b - d) (by grind)
  constructor <;> grind

/-- A frame origin has x = β ct. Requiring its new x coordinate to vanish
    fixes the off-diagonal coefficient, leaving a common scale a. -/
theorem longitudinal_light_rays_and_origin (a b d e β : K)
    (forward : a + b = d + e) (backward : a - b = -(d - e))
    (origin : d + e * β = 0) (twoCancel : ∀ u : K, 2 * u = 0 → u = 0) :
    e = a ∧ b = -(a * β) ∧ d = -(a * β) := by
  obtain ⟨ha, hb⟩ := longitudinal_light_rays_fix_shape a b d e forward backward twoCancel
  have hd : d = -(a * β) := by rw [← ha] at origin; grind
  exact ⟨ha.symm, hb.trans hd, hd⟩

/-- Preserving null rays alone permits an arbitrary common scale.
    For β = 0 and scale 2, a timelike interval changes from 1 to 4. -/
theorem light_rays_do_not_fix_scale :
    (2 : Rat) + 0 = 0 + 2 ∧ (2 : Rat) - 0 = -(0 - 2) ∧
      intervalSq (boostX (0 : Rat) 2 ⟨1, ⟨0, 0, 0⟩⟩) = 4 ∧
      intervalSq (⟨1, ⟨0, 0, 0⟩⟩ : Event Rat) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- If the reverse frame uses the same scale, reciprocity is equivalent
    to the normalization required for interval preservation. -/
theorem boostX_reciprocity_iff (β γ : K) :
    (∀ e : Event K, boostX (-β) γ (boostX β γ e) = e) ↔
      γ ^ 2 * (1 - β ^ 2) = 1 := by
  constructor
  · intro reverse
    have h := congrArg Event.ct (reverse ⟨1, ⟨0, 0, 0⟩⟩)
    simp only [boostX] at h
    grind
  · intro normalized e
    exact boostX_reverse β γ e normalized

end Lorentz

end ZhangUnifiedField
