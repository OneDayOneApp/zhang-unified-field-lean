/-
Copyright: no copyright intended.

# Transport between `Fin 3 → ℝ` and `EuclideanSpace ℝ (Fin 3)`

The project defines its fields on `Fin 3 → ℝ` (product measure, sup norm), while the
polar-coordinate / Haar-measure machinery of Mathlib lives on
`EuclideanSpace ℝ (Fin 3) = WithLp 2 (Fin 3 → ℝ)` (L2 norm, Haar volume).

The two are the same type up to the reducible wrapper `WithLp 2`, and
`PiLp.volume_preserving_toLp` records that `WithLp.toLp 2` carries the product
(Lebesgue) measure on `Fin 3 → ℝ` to the Haar measure on `EuclideanSpace`.

This file is self-contained (Mathlib only) and proves:

* `integral_fin_to_euclid` — change of variables for the volume integral;
* `toLp_apply`, `ofLp_apply` — componentwise descriptions of `WithLp.toLp` /
  `WithLp.equiv`;
* `fderiv_comp_toLp` — the chain rule for `f ∘ WithLp.toLp`, together with the
  bundled continuous linear map `toLpCLM` and its `HasFDerivAt` form.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Basic
-- The two imports above do not provide the Bochner integral notation `∫` nor the
-- chain rule / derivative of continuous linear maps, so we add the minimal Mathlib
-- imports needed to *state* and *prove* the results below.
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section

open MeasureTheory

namespace EuclidTransport

/-! ### (1) Transport of the volume integral -/

/-- **Change of variables** between the product measure on `Fin 3 → ℝ` and the Haar
measure on `EuclideanSpace ℝ (Fin 3)`: integrating over `EuclideanSpace ℝ (Fin 3)` is
the same as integrating the precomposition with `WithLp.toLp 2` over `Fin 3 → ℝ`. -/
theorem integral_fin_to_euclid (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ y, f y ∂volume = ∫ x : (Fin 3 → ℝ), f (WithLp.toLp 2 x) ∂volume :=
  ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f).symm

/-- The same statement with the integrals written without an explicit measure. -/
theorem integral_fin_to_euclid' (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ y, f y = ∫ x : (Fin 3 → ℝ), f (WithLp.toLp 2 x) :=
  integral_fin_to_euclid f

/-! ### (2) Componentwise description of `WithLp.toLp` and `WithLp.equiv` -/

/-- `WithLp.toLp` is the identity on components: the `i`-th component of
`WithLp.toLp 2 x` is `x i`. -/
theorem toLp_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    WithLp.ofLp (WithLp.toLp 2 x) i = x i := rfl

/-- `WithLp.equiv` is the identity on components: the `i`-th component of
`WithLp.equiv 2 V y` is the `i`-th component `WithLp.ofLp y` of `y`. -/
theorem ofLp_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    WithLp.equiv 2 (Fin 3 → ℝ) y i = WithLp.ofLp y i := rfl

/-- Function-level version of `toLp_apply`: the underlying function of
`WithLp.toLp 2 x` is `x`. -/
theorem ofLp_toLp_eq (x : Fin 3 → ℝ) :
    WithLp.ofLp (WithLp.toLp 2 x) = x := rfl

/-- Function-level version of `ofLp_apply`: `WithLp.equiv` is `WithLp.ofLp`. -/
theorem equiv_apply_eq_ofLp (y : EuclideanSpace ℝ (Fin 3)) :
    WithLp.equiv 2 (Fin 3 → ℝ) y = WithLp.ofLp y := rfl

/-- `WithLp.toLp` and `WithLp.equiv` are mutually inverse on components. -/
@[simp]
theorem toLp_ofLp_apply (y : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (WithLp.ofLp y) = y := rfl

/-! ### (3) The chain rule for `f ∘ WithLp.toLp` -/

/-- `WithLp.toLp 2` bundled as a continuous linear map
`(Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)`. -/
def toLpCLM : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

/-- The underlying function of `toLpCLM` is `WithLp.toLp 2`. -/
@[simp]
theorem toLpCLM_apply (x : Fin 3 → ℝ) : toLpCLM x = WithLp.toLp 2 x := rfl

/-- `toLpCLM` has itself as derivative. -/
theorem hasFDerivAt_toLpCLM (x : Fin 3 → ℝ) :
    HasFDerivAt (fun x : Fin 3 → ℝ => WithLp.toLp 2 x) toLpCLM x :=
  toLpCLM.hasFDerivAt

/-- **Chain rule for `WithLp.toLp 2`**: if `f : EuclideanSpace ℝ (Fin 3) → ℝ` is
differentiable at `WithLp.toLp 2 x`, then the derivative of
`fun x : Fin 3 → ℝ => f (WithLp.toLp 2 x)` at `x` is the derivative of `f` at
`WithLp.toLp 2 x`, composed with `WithLp.toLp 2` (seen as a continuous linear map). -/
theorem fderiv_comp_toLp (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 x)) :
    fderiv ℝ (fun x : Fin 3 → ℝ => f (WithLp.toLp 2 x)) x =
      (fderiv ℝ f (WithLp.toLp 2 x)).comp toLpCLM := by
  have h : HasFDerivAt (fun x : Fin 3 → ℝ => f (WithLp.toLp 2 x))
      ((fderiv ℝ f (WithLp.toLp 2 x)).comp toLpCLM) x :=
    HasFDerivAt.comp (x := x) hf.hasFDerivAt toLpCLM.hasFDerivAt
  exact h.fderiv

/-- The `HasFDerivAt` form of `fderiv_comp_toLp`, with an explicit derivative `f'`. -/
theorem hasFDerivAt_comp_toLp (f : EuclideanSpace ℝ (Fin 3) → ℝ) (f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (x : Fin 3 → ℝ) (hf : HasFDerivAt f f' (WithLp.toLp 2 x)) :
    HasFDerivAt (fun x : Fin 3 → ℝ => f (WithLp.toLp 2 x)) (f'.comp toLpCLM) x :=
  HasFDerivAt.comp (x := x) hf toLpCLM.hasFDerivAt

end EuclidTransport
