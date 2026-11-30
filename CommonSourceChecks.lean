import FieldChecks

namespace ZhangUnifiedField

/-- No prediction function on the shared motion and mass data can reproduce
    the Coulomb field for every configuration admitted by MomentumModel.
    The test point, radius and electrostatic constants are fixed in this
    statement. A source law that restricts the allowed q changes the premise. -/
theorem no_electric_predictor_from_momentum_data :
    ¬ ∃ predict : Rat → Rat → Rat → Vec3 Rat → Vec3 Rat → Vec3 Rat → Vec3 Rat,
      ∀ c m₀ m C₀ C v, MomentumModel c m₀ m C₀ C v →
        ∀ q : Rat, predict c m₀ m C₀ C v = coulombField q 1 1 1 ⟨1, 0, 0⟩ := by
  rintro ⟨predict, hp⟩
  have witness := momentum_does_not_fix_electric_source
  dsimp only at witness
  obtain ⟨hm, different⟩ := witness
  let direction : Vec3 Rat := ⟨1, 0, 0⟩
  let rest : Vec3 Rat := ⟨0, 0, 0⟩
  have h0 := hp 1 1 1 direction direction rest hm 0
  have h1 := hp 1 1 1 direction direction rest hm 1
  exact different (congrArg Vec3.x (h0.symm.trans h1))

end ZhangUnifiedField
