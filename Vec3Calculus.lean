import UnifiedField
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ZhangUnifiedField

/-- Componentwise derivative of a curve in three-dimensional real space. -/
def HasVec3DerivAt (f : ℝ → Vec3 ℝ) (v : Vec3 ℝ) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).x) v.x t ∧
  HasDerivAt (fun s => (f s).y) v.y t ∧
  HasDerivAt (fun s => (f s).z) v.z t

end ZhangUnifiedField
