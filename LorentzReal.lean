import UnifiedField
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ZhangUnifiedField

/-- The time-orientation-preserving scale for a subluminal real boost. -/
noncomputable def lorentzGamma (β : ℝ) : ℝ := 1 / Real.sqrt (1 - β ^ 2)

theorem lorentzGamma_positive_normalized {β : ℝ} (hβ : |β| < 1) :
    0 < lorentzGamma β ∧ lorentzGamma β ^ 2 * (1 - β ^ 2) = 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hβ
  have hd : 0 < 1 - β ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 - β by linarith) (show 0 < 1 + β by linarith)]
  constructor
  · exact one_div_pos.mpr (Real.sqrt_pos_of_pos hd)
  · unfold lorentzGamma
    rw [div_pow, one_pow, Real.sq_sqrt hd.le]
    field_simp [ne_of_gt hd]

theorem lorentzGamma_unique {β γ : ℝ} (hβ : |β| < 1) (hγ : 0 < γ)
    (normalized : γ ^ 2 * (1 - β ^ 2) = 1) :
    γ = lorentzGamma β := by
  obtain ⟨hpos, hnorm⟩ := lorentzGamma_positive_normalized hβ
  have hz : (1 - β ^ 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at normalized
    exact zero_ne_one normalized
  have hfactor : (γ ^ 2 - lorentzGamma β ^ 2) * (1 - β ^ 2) = 0 := by
    rw [sub_mul, normalized, hnorm, sub_self]
  have hs : γ ^ 2 - lorentzGamma β ^ 2 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hz
  have hproduct : (γ - lorentzGamma β) * (γ + lorentzGamma β) = 0 := by
    calc
      _ = γ ^ 2 - lorentzGamma β ^ 2 := by ring
      _ = 0 := hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_right (ne_of_gt (add_pos hγ hpos)))

end ZhangUnifiedField
