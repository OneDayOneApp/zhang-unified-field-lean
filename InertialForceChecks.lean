import FieldChecks

namespace ZhangUnifiedField

section

variable {K : Type} [Lean.Grind.Field K]

/-- A Newtonian gravitational force in the same frame and units as the
    §5.2 candidate. The mass here is the test body's inertial mass. -/
def testBodyGravityForce (m : K) (g : Vec3 K) : Vec3 K :=
  scale m g

private theorem scale_cancel_nonzero (m : K) (x y : Vec3 K) (hm : m ≠ 0)
    (h : scale m x = scale m y) : x = y := by
  have hx := congrArg Vec3.x h
  have hy := congrArg Vec3.y h
  have hz := congrArg Vec3.z h
  cases x
  cases y
  simp only [scale] at hx hy hz
  congr 1 <;> grind

/-- The signed inertial term balances gravity exactly for free-fall
    acceleration, provided the test mass is nonzero. -/
theorem inertial_balances_gravity_iff (m dm : K) (C v dC a g : Vec3 K) (hm : m ≠ 0) :
    (momentumTerms m dm C v dC a).inertialCandidate =
      scale (-1) (testBodyGravityForce m g) ↔ a = g := by
  have hn : -m ≠ 0 := by grind
  have negForce : scale (-1) (testBodyGravityForce m g) = scale (-m) g := by
    simp only [testBodyGravityForce, scale]
    congr 1 <;> grind
  rw [negForce]
  change scale (-m) a = scale (-m) g ↔ a = g
  exact ⟨scale_cancel_nonzero (-m) a g hn, fun h => congrArg (scale (-m)) h⟩

/-- Direct equality with gravity gives the opposite acceleration sign. -/
theorem inertial_equals_gravity_iff (m dm : K) (C v dC a g : Vec3 K) (hm : m ≠ 0) :
    (momentumTerms m dm C v dC a).inertialCandidate =
      testBodyGravityForce m g ↔ a = scale (-1) g := by
  have hn : -m ≠ 0 := by grind
  have positiveForce : testBodyGravityForce m g = scale (-m) (scale (-1) g) := by
    simp only [testBodyGravityForce, scale]
    congr 1 <;> grind
  rw [positiveForce]
  change scale (-m) a = scale (-m) (scale (-1) g) ↔ a = scale (-1) g
  exact ⟨scale_cancel_nonzero (-m) a _ hn, fun h => congrArg (scale (-m)) h⟩

end

end ZhangUnifiedField
