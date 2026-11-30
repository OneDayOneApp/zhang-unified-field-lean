import MovingFieldCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MeasureTheory

namespace ZhangUnifiedField

abbrev SpatialCoordinates := Fin 3 → ℝ

def spatialVec (p : SpatialCoordinates) : Vec3 ℝ := ⟨p 0, p 1, p 2⟩

/-- Components of the §10.1 electric field, in relative spatial coordinates. -/
noncomputable def movingElectricCoordinate (β k : ℝ) (i : Fin 3)
    (p : SpatialCoordinates) : ℝ :=
  movingElectricComponent k (p i) (ellipsoidSq β (spatialVec p))

/-- An inverse-square bound in the sup norm on real spatial coordinates. -/
theorem movingElectricCoordinate_bound (β k s : ℝ) (i : Fin 3) (p : SpatialCoordinates)
    (hs : 0 < s) (hβ : s ^ 2 = 1 - β ^ 2) :
    ‖movingElectricCoordinate β k i p‖ ≤ (|k| / s ^ 3) * ‖p‖ ^ (-(2 : ℝ)) := by
  let Q := ellipsoidSq β (spatialVec p)
  have hs₂ : 0 < s ^ 2 := pow_pos hs 2
  have hsOne : s ^ 2 ≤ 1 := by rw [hβ]; nlinarith [sq_nonneg β]
  have weighted : Q = (p 0) ^ 2 + s ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2) := by
    simp only [Q, ellipsoidSq, spatialVec, ← hβ]
  have hQ : 0 ≤ Q := by
    rw [weighted]
    positivity
  have boundSq (j : Fin 3) : s ^ 2 * (p j) ^ 2 ≤ Q := by
    rw [weighted]
    fin_cases j
    · change s ^ 2 * (p 0) ^ 2 ≤ _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsOne) (sq_nonneg (p 0)),
        mul_nonneg hs₂.le (add_nonneg (sq_nonneg (p 1)) (sq_nonneg (p 2)))]
    · change s ^ 2 * (p 1) ^ 2 ≤ _
      nlinarith only [sq_nonneg (p 0), mul_nonneg hs₂.le (sq_nonneg (p 2))]
    · change s ^ 2 * (p 2) ^ 2 ≤ _
      nlinarith only [sq_nonneg (p 0), mul_nonneg hs₂.le (sq_nonneg (p 1))]
  have boundNorm : ‖p‖ ≤ Real.sqrt Q / s := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs.le)).2
    intro j
    rw [Real.norm_eq_abs, le_div_iff₀ hs]
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hs.le) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt hQ]
    simpa only [mul_comm] using boundSq j
  have hsqrt : s * ‖p‖ ≤ Real.sqrt Q := by
    have h := (le_div_iff₀ hs).mp boundNorm
    simpa only [mul_comm] using h
  have hrad := norm_nonneg p
  by_cases hp : ‖p‖ = 0
  · have hz : p = 0 := norm_eq_zero.mp hp
    subst p
    simp only [movingElectricCoordinate, movingElectricComponent, Pi.zero_apply, mul_zero,
      zero_div, norm_zero]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg hs.le _))
      (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) _)
  · have hradPos : 0 < ‖p‖ := lt_of_le_of_ne hrad (Ne.symm hp)
    have hsR : 0 < s * ‖p‖ := mul_pos hs hradPos
    have hQroot : 0 < Real.sqrt Q := lt_of_lt_of_le hsR hsqrt
    have qbound : (s * ‖p‖) ^ 2 ≤ Q := by
      rw [← Real.sq_sqrt hQ]
      exact (sq_le_sq₀ hsR.le (Real.sqrt_nonneg _)).mpr hsqrt
    have denom : (s * ‖p‖) ^ 2 * (s * ‖p‖) ≤ Q * Real.sqrt Q :=
      mul_le_mul qbound hsqrt hsR.le hQ
    have hden : 0 < (s * ‖p‖) ^ 2 * (s * ‖p‖) := mul_pos (pow_pos hsR _) hsR
    have hdQ : 0 < Q * Real.sqrt Q := lt_of_lt_of_le hden denom
    have hi : |p i| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
    calc
      ‖movingElectricCoordinate β k i p‖ = |k| * |p i| / (Q * Real.sqrt Q) := by
        simp only [movingElectricCoordinate, movingElectricComponent, Real.norm_eq_abs,
          abs_div, abs_mul, abs_of_nonneg hQ, abs_of_nonneg hQroot.le, Q]
      _ ≤ |k| * ‖p‖ / (Q * Real.sqrt Q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hdQ.le
      _ ≤ |k| * ‖p‖ / ((s * ‖p‖) ^ 2 * (s * ‖p‖)) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hrad) hden denom
      _ = _ := by
        rw [Real.rpow_neg hrad, Real.rpow_two]
        field_simp [hs.ne', hp]

/-- Each electric-field component defines a locally integrable function on
    three-dimensional relative space, including neighborhoods of the charge. -/
theorem movingElectricCoordinate_locallyIntegrable (β k s : ℝ) (i : Fin 3)
    (hs : 0 < s) (hβ : s ^ 2 = 1 - β ^ 2) :
    LocallyIntegrable (movingElectricCoordinate β k i) volume := by
  have hd : Module.finrank ℝ SpatialCoordinates = 3 := by
    simp [SpatialCoordinates]
  refine locallyIntegrable_of_norm_le_rpow (by rw [hd]; decide)
    (α := (2 : ℝ)) (C := |k| / s ^ 3) (by rw [hd]; norm_num) ?_ ?_
  · exact Filter.Eventually.of_forall (movingElectricCoordinate_bound β k s i · hs hβ)
  · apply Measurable.aestronglyMeasurable
    unfold movingElectricCoordinate movingElectricComponent ellipsoidSq spatialVec
    fun_prop

private theorem locallyIntegrable_const_mul_real {f : SpatialCoordinates → ℝ}
    (hf : LocallyIntegrable f volume) (a : ℝ) :
    LocallyIntegrable (fun p => a * f p) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  exact (hf K hK).const_mul a

/-- With B = β eₓ × E, its three coordinates are locally integrable as well. -/
theorem movingMagneticCoordinates_locallyIntegrable (β k s : ℝ)
    (hs : 0 < s) (hβ : s ^ 2 = 1 - β ^ 2) :
    LocallyIntegrable (fun _ : SpatialCoordinates => (0 : ℝ)) volume ∧
    LocallyIntegrable (fun p => -β * movingElectricCoordinate β k 2 p) volume ∧
    LocallyIntegrable (fun p => β * movingElectricCoordinate β k 1 p) volume :=
  ⟨locallyIntegrable_const 0,
    locallyIntegrable_const_mul_real (movingElectricCoordinate_locallyIntegrable β k s 2 hs hβ) (-β),
    locallyIntegrable_const_mul_real (movingElectricCoordinate_locallyIntegrable β k s 1 hs hβ) β⟩

/-- The electric field can be paired by Lebesgue integration with any
    continuous compactly supported scalar test on a spatial slice. -/
theorem movingElectricCoordinate_integrable_against_test (β k s : ℝ) (i : Fin 3)
    (hs : 0 < s) (hβ : s ^ 2 = 1 - β ^ 2) {φ : SpatialCoordinates → ℝ}
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    Integrable (fun p => movingElectricCoordinate β k i p * φ p) volume := by
  simpa only [smul_eq_mul] using
    (movingElectricCoordinate_locallyIntegrable β k s i hs hβ)
      |>.integrable_smul_right_of_hasCompactSupport hφ hcompact

end ZhangUnifiedField
