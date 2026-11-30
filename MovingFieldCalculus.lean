import FieldChecks
import Vec3Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ZhangUnifiedField

/-- Scalar denominator used for the uniformly moving point charge in §10.1. -/
noncomputable def movingElectricComponent (k u Q : ℝ) : ℝ :=
  k * u / (Q * Real.sqrt Q)

/-- Differentiates a field component along a curve. Q is the squared
    ellipsoidal radius and must be positive at the evaluation point. -/
theorem movingElectricComponent_hasDerivAt (k : ℝ)
    {u Q : ℝ → ℝ} {du dQ t : ℝ}
    (hu : HasDerivAt u du t) (hQ : HasDerivAt Q dQ t) (hpos : 0 < Q t) :
    HasDerivAt (fun s => movingElectricComponent k (u s) (Q s))
      (k / (Q t ^ 2 * Real.sqrt (Q t)) *
        (Q t * du - (3 / 2) * u t * dQ)) t := by
  have hq := ne_of_gt hpos
  have hs := ne_of_gt (Real.sqrt_pos_of_pos hpos)
  have hden : HasDerivAt (fun s => Q s * Real.sqrt (Q s))
      (dQ * Real.sqrt (Q t) + Q t * (dQ / (2 * Real.sqrt (Q t)))) t :=
    hQ.mul (hQ.sqrt hq)
  have simplifyDenRate :
      dQ * Real.sqrt (Q t) + Q t * (dQ / (2 * Real.sqrt (Q t))) =
        (3 / 2) * dQ * Real.sqrt (Q t) := by
    calc
      _ = dQ * Real.sqrt (Q t) + Real.sqrt (Q t) ^ 2 *
          (dQ / (2 * Real.sqrt (Q t))) := by rw [Real.sq_sqrt hpos.le]
      _ = _ := by field_simp [hs]; ring
  rw [simplifyDenRate] at hden
  have h := (hu.const_mul k).fun_div hden (mul_ne_zero hq hs)
  change HasDerivAt (fun s => movingElectricComponent k (u s) (Q s)) _ t at h
  convert h using 1
  field_simp [hq, hs]


def shiftedPoint (p d : Vec3 ℝ) (s : ℝ) : Vec3 ℝ :=
  ⟨p.x + d.x * s, p.y + d.y * s, p.z + d.z * s⟩

def ellipsoidSq (β : ℝ) (p : Vec3 ℝ) : ℝ :=
  p.x ^ 2 + (1 - β ^ 2) * (p.y ^ 2 + p.z ^ 2)

noncomputable def movingElectricAt (β k : ℝ) (p : Vec3 ℝ) : Vec3 ℝ :=
  ⟨movingElectricComponent k p.x (ellipsoidSq β p),
   movingElectricComponent k p.y (ellipsoidSq β p),
   movingElectricComponent k p.z (ellipsoidSq β p)⟩

/-- Derivative in any straight direction in relative coordinates.
    In particular d = (−β,0,0) is the laboratory time direction. -/
theorem movingElectricAt_directional (β k : ℝ) (p d : Vec3 ℝ)
    (hp : 0 < ellipsoidSq β p) :
    let Q := ellipsoidSq β p
    let L := p.x * d.x + (1 - β ^ 2) * (p.y * d.y + p.z * d.z)
    let w := k / (Q ^ 2 * Real.sqrt Q)
    HasVec3DerivAt (fun s => movingElectricAt β k (shiftedPoint p d s))
      ⟨w * (Q * d.x - 3 * p.x * L), w * (Q * d.y - 3 * p.y * L),
        w * (Q * d.z - 3 * p.z * L)⟩ 0 := by
  dsimp only
  have affine (a b : ℝ) : HasDerivAt (fun s : ℝ => a + b * s) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a)
  have sq (a b : ℝ) : HasDerivAt (fun s : ℝ => (a + b * s) ^ 2) (2 * a * b) 0 := by
    simpa using (affine a b).fun_pow 2
  have qrate : HasDerivAt (fun s => ellipsoidSq β (shiftedPoint p d s))
      (2 * (p.x * d.x + (1 - β ^ 2) * (p.y * d.y + p.z * d.z))) 0 := by
    have h := (sq p.x d.x).fun_add
      (((sq p.y d.y).fun_add (sq p.z d.z)).const_mul (1 - β ^ 2))
    have coefficient :
        2 * (p.x * d.x + (1 - β ^ 2) * (p.y * d.y + p.z * d.z)) =
          2 * p.x * d.x + (1 - β ^ 2) * (2 * p.y * d.y + 2 * p.z * d.z) := by
      ring
    rw [coefficient]
    simpa only [ellipsoidSq, shiftedPoint] using h
  have qzero : ellipsoidSq β (shiftedPoint p d 0) = ellipsoidSq β p := by
    simp [ellipsoidSq, shiftedPoint]
  have component (a b : ℝ) :
      HasDerivAt (fun s => movingElectricComponent k (a + b * s)
        (ellipsoidSq β (shiftedPoint p d s)))
        (k / (ellipsoidSq β p ^ 2 * Real.sqrt (ellipsoidSq β p)) *
          (ellipsoidSq β p * b - 3 * a *
            (p.x * d.x + (1 - β ^ 2) * (p.y * d.y + p.z * d.z)))) 0 := by
    have h := movingElectricComponent_hasDerivAt k (affine a b) qrate (qzero ▸ hp)
    rw [qzero] at h
    simp only [mul_zero, add_zero] at h
    convert h using 1; ring
  exact ⟨component p.x d.x, component p.y d.y, component p.z d.z⟩

theorem movingElectricAt_spatial (β k : ℝ) (p : Vec3 ℝ) (hp : 0 < ellipsoidSq β p) :
    let Q := ellipsoidSq β p
    let E := movingElectricSpatial β (k / (Q ^ 2 * Real.sqrt Q)) p.x p.y p.z
    HasVec3DerivAt (fun s => movingElectricAt β k (shiftedPoint p ⟨1, 0, 0⟩ s)) E.x 0 ∧
    HasVec3DerivAt (fun s => movingElectricAt β k (shiftedPoint p ⟨0, 1, 0⟩ s)) E.y 0 ∧
    HasVec3DerivAt (fun s => movingElectricAt β k (shiftedPoint p ⟨0, 0, 1⟩ s)) E.z 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · convert movingElectricAt_directional β k p ⟨1, 0, 0⟩ hp using 2 <;>
      simp only [movingElectricSpatial, ellipsoidSq] <;> congr 1 <;> ring
  · convert movingElectricAt_directional β k p ⟨0, 1, 0⟩ hp using 2 <;>
      simp only [movingElectricSpatial, ellipsoidSq] <;> congr 1 <;> ring
  · convert movingElectricAt_directional β k p ⟨0, 0, 1⟩ hp using 2 <;>
      simp only [movingElectricSpatial, ellipsoidSq] <;> congr 1 <;> ring


theorem movingElectricAt_time (β k : ℝ) (p : Vec3 ℝ) (hp : 0 < ellipsoidSq β p) :
    let Q := ellipsoidSq β p
    let E := movingElectricSpatial β (k / (Q ^ 2 * Real.sqrt Q)) p.x p.y p.z
    HasVec3DerivAt (fun s => movingElectricAt β k (shiftedPoint p ⟨-β, 0, 0⟩ s))
      (scale (-β) E.x) 0 := by
  dsimp only
  let Q := ellipsoidSq β p
  let w := k / (Q ^ 2 * Real.sqrt Q)
  have rate : scale (-β) (movingElectricSpatial β w p.x p.y p.z).x =
      ⟨w * (Q * (-β) - 3 * p.x * (p.x * (-β))),
       w * (Q * 0 - 3 * p.y * (p.x * (-β))),
       w * (Q * 0 - 3 * p.z * (p.x * (-β)))⟩ := by
    simp only [movingElectricSpatial, scale, Q, ellipsoidSq]
    congr 1 <;> ring
  change HasVec3DerivAt _ (scale (-β) (movingElectricSpatial β w p.x p.y p.z).x) 0
  rw [rate]
  simpa only [mul_zero, add_zero] using
    (movingElectricAt_directional β k p ⟨-β, 0, 0⟩ hp)

noncomputable def movingMagneticAt (β k : ℝ) (p : Vec3 ℝ) : Vec3 ℝ :=
  cross ⟨β, 0, 0⟩ (movingElectricAt β k p)

private theorem axisCross_derivative (β t : ℝ) {E : ℝ → Vec3 ℝ} {dE : Vec3 ℝ}
    (h : HasVec3DerivAt E dE t) :
    HasVec3DerivAt (fun s => cross ⟨β, 0, 0⟩ (E s)) (cross ⟨β, 0, 0⟩ dE) t := by
  obtain ⟨_, hy, hz⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa [cross] using (hasDerivAt_const t (0 : ℝ))
  · simpa [cross, neg_mul] using hz.const_mul (-β)
  · simpa [cross] using hy.const_mul β

theorem movingMagneticAt_derivatives (β k : ℝ) (p : Vec3 ℝ) (hp : 0 < ellipsoidSq β p) :
    let Q := ellipsoidSq β p
    let E := movingElectricSpatial β (k / (Q ^ 2 * Real.sqrt Q)) p.x p.y p.z
    let B := movingMagneticSpatial β E
    HasVec3DerivAt (fun s => movingMagneticAt β k (shiftedPoint p ⟨1, 0, 0⟩ s)) B.x 0 ∧
    HasVec3DerivAt (fun s => movingMagneticAt β k (shiftedPoint p ⟨0, 1, 0⟩ s)) B.y 0 ∧
    HasVec3DerivAt (fun s => movingMagneticAt β k (shiftedPoint p ⟨0, 0, 1⟩ s)) B.z 0 ∧
    HasVec3DerivAt (fun s => movingMagneticAt β k (shiftedPoint p ⟨-β, 0, 0⟩ s))
      (scale (-β) B.x) 0 := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := movingElectricAt_spatial β k p hp
  refine ⟨axisCross_derivative β 0 hx, axisCross_derivative β 0 hy,
    axisCross_derivative β 0 hz, ?_⟩
  have commute (u : Vec3 ℝ) :
      cross ⟨β, 0, 0⟩ (scale (-β) u) = scale (-β) (cross ⟨β, 0, 0⟩ u) := by
    simp only [cross, scale]
    congr 1 <;> ring
  have ht := axisCross_derivative β 0 (movingElectricAt_time β k p hp)
  rw [commute] at ht
  exact ht

end ZhangUnifiedField
