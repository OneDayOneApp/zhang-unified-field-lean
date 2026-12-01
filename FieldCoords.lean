import FieldTrace

/-!
# 坐标搬运：`Coords3` 与 `Fin 3 → ℝ`

散度定理只在 `Fin 3 → ℝ` 上表述。本文件建立两种坐标之间的搬运：

* `toFin : Coords3 → (Fin 3 → ℝ)`、`ofFin : (Fin 3 → ℝ) → Coords3`，互逆；
* `fieldFin`：把电场搬到 `Fin 3 → ℝ` 上，`fieldFin β k v = toFin (fieldCoords β k (ofFin v))`；
* `fieldFin_apply`：逐分量等于 `movingElectricComponent k (v i) (Qsq β (ofFin v))`。

尚未完成的是 `fderiv` 的搬运（把 `FieldTrace.fderiv_trace_fieldCoords` 变成
`Fin 3` 坐标下的迹为零），以及随后的盒子实例化。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 三元组 → `Fin 3 → ℝ`。 -/
def toFin (q : Coords3) : Fin 3 → ℝ := ![q.1, q.2.1, q.2.2]

/-- `Fin 3 → ℝ` → 三元组。 -/
def ofFin (v : Fin 3 → ℝ) : Coords3 := (v 0, v 1, v 2)

theorem ofFin_toFin (q : Coords3) : ofFin (toFin q) = q := by
  rcases q with ⟨a, b, c⟩
  rfl

theorem toFin_ofFin (v : Fin 3 → ℝ) : toFin (ofFin v) = v := by
  funext i
  fin_cases i <;> rfl

/-- 电场搬到 `Fin 3 → ℝ` 坐标。 -/
noncomputable def fieldFin (β k : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  toFin (fieldCoords β k (ofFin v))

/-- 逐分量公式。 -/
theorem fieldFin_apply (β k : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    fieldFin β k v i = movingElectricComponent k (v i) (Qsq β (ofFin v)) := by
  fin_cases i <;> rfl

/-- 搬运与场定义相容。 -/
theorem fieldFin_toFin (β k : ℝ) (q : Coords3) :
    fieldFin β k (toFin q) = toFin (fieldCoords β k q) := by
  simp only [fieldFin, ofFin_toFin]

end ZhangUnifiedField
