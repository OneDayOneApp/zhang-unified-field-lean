import FieldSmooth

namespace ZhangUnifiedField

open MeasureTheory

def shiftC (q d : Coords3) (s : ℝ) : Coords3 :=
  (q.1 + d.1 * s, q.2.1 + d.2.1 * s, q.2.2 + d.2.2 * s)

example (β k : ℝ) (q d : Coords3) (s : ℝ) :
    fieldCoords β k (shiftC q d s) =
      vec3Coords (movingElectricAt β k (shiftedPoint (coordsVec3 q) (coordsVec3 d) s)) := by
  unfold fieldCoords fieldComponent vec3Coords movingElectricAt shiftedPoint coordsVec3
    Qsq ellipsoidSq shiftC movingElectricComponent
  rfl

end ZhangUnifiedField
