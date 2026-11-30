import UnifiedField

namespace ZhangUnifiedField

variable {K : Type} [Lean.Grind.Field K]

/-- A trajectory with nonzero cylindrical radius never meets its axis.
    In particular a single such trajectory cannot provide intersections
    in every direction on a sphere centered on the axis. -/
theorem helix_misses_axis (S A : K → K) (center : Vec3 K) (R ω h t : K)
    (unit : S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) (hR : R ≠ 0) :
    ¬ ((helix S A center R ω h t).x = center.x ∧
      (helix S A center R ω h t).y = center.y) := by
  rintro ⟨hx, hy⟩
  have radius := helix_cylinder S A center R ω h t unit
  rw [hx, hy] at radius
  grind

/-- For any sphere centered on the axis, its two axial directions cannot
    both be supplied by this trajectory. Indeed the upper axial point is
    already excluded. No assumptions on time or axial speed are required. -/
theorem helix_no_axial_sphere_point (S A : K → K) (center : Vec3 K) (R ω h r : K)
    (unit : ∀ t, S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1) (hR : R ≠ 0) :
    ¬ ∃ t, helix S A center R ω h t = ⟨center.x, center.y, center.z + r⟩ := by
  rintro ⟨t, ht⟩
  have hx := congrArg Vec3.x ht
  have hy := congrArg Vec3.y ht
  exact helix_misses_axis S A center R ω h t (unit t) hR ⟨hx, hy⟩

/-- A fixed-radius helix misses every point off its cylinder. In a real
    sphere model this excludes any polar cap with transverse radius < R. -/
theorem helix_misses_off_cylinder (S A : K → K) (center p : Vec3 K) (R ω h : K)
    (unit : ∀ t, S (ω * t) ^ 2 + A (ω * t) ^ 2 = 1)
    (off : (p.x - center.x) ^ 2 + (p.y - center.y) ^ 2 ≠ R ^ 2) :
    ¬ ∃ t, helix S A center R ω h t = p := by
  rintro ⟨t, hit⟩
  have rad := helix_cylinder S A center R ω h t (unit t)
  rw [hit] at rad
  exact off rad

end ZhangUnifiedField
