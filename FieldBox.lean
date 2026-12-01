import FieldCoords
import BoxFlux

/-!
# 把散度为零搬到 `Fin 3 → ℝ` 坐标

`FieldTrace` 在 `Coords3` 上证明了 `fderiv` 的迹为零。散度定理需要 `Fin 3 → ℝ`
坐标下的场，本文件给出：

* `toFinL` / `ofFinL`：两个方向的连续线性映射；
* `hasFDerivAt_fieldFin`：`fderiv` 沿坐标搬运的链式法则；
* `fderiv_trace_fieldFin`：`Fin 3` 坐标下散度为零。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 线性版 `toFin`。 -/
def toFinLM : Coords3 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := toFin
  map_add' := by
    intro a b
    funext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c a
    funext i
    fin_cases i <;> rfl

/-- 线性版 `ofFin`。 -/
def ofFinLM : (Fin 3 → ℝ) →ₗ[ℝ] Coords3 where
  toFun := ofFin
  map_add' := by
    intro a b
    rfl
  map_smul' := by
    intro c a
    rfl

/-- `Coords3 → Fin 3 → ℝ` 的连续线性映射。 -/
noncomputable def toFinL : Coords3 →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap toFinLM

/-- `(Fin 3 → ℝ) → Coords3` 的连续线性映射。 -/
noncomputable def ofFinL : (Fin 3 → ℝ) →L[ℝ] Coords3 :=
  LinearMap.toContinuousLinearMap ofFinLM

@[simp] theorem toFinL_apply (q : Coords3) : toFinL q = toFin q := rfl

@[simp] theorem ofFinL_apply (v : Fin 3 → ℝ) : ofFinL v = ofFin v := rfl

/-- 场的坐标搬运形式。 -/
theorem fieldFin_eq_comp (β k : ℝ) :
    fieldFin β k = fun v : Fin 3 → ℝ => toFinL (fieldCoords β k (ofFinL v)) := by
  funext v
  simp only [fieldFin, ofFinL_apply, toFinL_apply]

/-- `fderiv` 沿坐标搬运的链式法则。 -/
theorem hasFDerivAt_fieldFin (β k : ℝ) {v : Fin 3 → ℝ} (hv : 0 < Qsq β (ofFin v)) :
    HasFDerivAt (fieldFin β k)
      (toFinL.comp ((fderiv ℝ (fieldCoords β k) (ofFin v)).comp ofFinL)) v := by
  have hq : 0 < Qsq β (ofFin v) := hv
  have hf : HasFDerivAt (fieldCoords β k) (fderiv ℝ (fieldCoords β k) (ofFin v)) (ofFin v) :=
    hasFDerivAt_fieldCoords β k hq
  have h1 : HasFDerivAt (fun v : Fin 3 → ℝ => ofFinL v) ofFinL v := ofFinL.hasFDerivAt
  have h2 : HasFDerivAt (fun v : Fin 3 → ℝ => fieldCoords β k (ofFinL v))
      ((fderiv ℝ (fieldCoords β k) (ofFin v)).comp ofFinL) v := by
    refine HasFDerivAt.comp v hf ?_
    simpa [ofFinL_apply] using h1
  have h3 : HasFDerivAt (fun v : Fin 3 → ℝ => toFinL (fieldCoords β k (ofFinL v)))
      (toFinL.comp ((fderiv ℝ (fieldCoords β k) (ofFin v)).comp ofFinL)) v :=
    toFinL.hasFDerivAt.comp v h2
  rw [fieldFin_eq_comp]
  exact h3

/-- `Fin 3` 坐标下电场的散度为零。 -/
theorem fderiv_trace_fieldFin (β k : ℝ) {v : Fin 3 → ℝ} (hv : 0 < Qsq β (ofFin v)) :
    ∑ i : Fin 3, (fderiv ℝ (fieldFin β k) v) (Pi.single i 1) i = 0 := by
  have hfd : fderiv ℝ (fieldFin β k) v =
      toFinL.comp ((fderiv ℝ (fieldCoords β k) (ofFin v)).comp ofFinL) :=
    (hasFDerivAt_fieldFin β k hv).fderiv
  rw [hfd]
  rw [Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, toFinL_apply, ofFinL_apply, ofFin]
  exact fderiv_trace_fieldCoords β k hv

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory

/-- 盒子落在 `{0 < Qsq}` 内时，`fieldFin` 在盒子上连续。 -/
theorem continuousOn_fieldFin (β k : ℝ) {a b : Fin 3 → ℝ}
    (hbox : ∀ x ∈ Set.Icc a b, 0 < Qsq β (ofFin x)) :
    ContinuousOn (fieldFin β k) (Set.Icc a b) := by
  rw [fieldFin_eq_comp]
  have h1 : ContinuousOn (fieldCoords β k) {q : Coords3 | 0 < Qsq β q} :=
    continuousOn_fieldCoords β k
  have h2 : ContinuousOn (fun v : Fin 3 → ℝ => ofFinL v) (Set.Icc a b) :=
    ofFinL.continuous.continuousOn
  have h3 : Set.MapsTo (fun v : Fin 3 → ℝ => ofFinL v) (Set.Icc a b)
      {q : Coords3 | 0 < Qsq β q} := by
    intro x hx
    show 0 < Qsq β (ofFinL x)
    rw [ofFinL_apply]
    exact hbox x hx
  have h4 : ContinuousOn (fun v : Fin 3 → ℝ => fieldCoords β k (ofFinL v)) (Set.Icc a b) :=
    h1.comp h2 h3
  exact toFinL.continuous.comp_continuousOn h4

/-- **远离电荷的盒子上，电场净通量为零**。 -/
theorem flux_zero_of_box_away_from_charge {a b : Fin 3 → ℝ} (hle : a ≤ b)
    (β k : ℝ) (hbox : ∀ x ∈ Set.Icc a b, 0 < Qsq β (ofFin x)) :
    ∑ i : Fin 3,
      ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          fieldFin β k (Fin.insertNth i (b i) x) i) -
        ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          fieldFin β k (Fin.insertNth i (a i) x) i) = 0 := by
  have hdiv : ∀ x ∈ Set.Icc a b,
      ∑ i : Fin 3, (fderiv ℝ (fieldFin β k) x) (Pi.single i 1) i = 0 :=
    fun x hx => fderiv_trace_fieldFin β k (hbox x hx)
  have hd : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      HasFDerivAt (fieldFin β k) (fderiv ℝ (fieldFin β k) x) x := by
    intro x hx
    have hxbox : x ∈ Set.Icc a b := by
      rw [Set.mem_Icc]
      exact ⟨fun i => le_of_lt (hx.1 i (Set.mem_univ i)).1,
        fun i => le_of_lt (hx.1 i (Set.mem_univ i)).2⟩
    have h := hasFDerivAt_fieldFin β k (hbox x hxbox)
    rwa [← h.fderiv] at h
  have hi : IntegrableOn (fun x => ∑ i : Fin 3, (fderiv ℝ (fieldFin β k) x) (Pi.single i 1) i)
      (Set.Icc a b) := by
    have hz : IntegrableOn (fun _ : Fin 3 → ℝ => (0 : ℝ)) (Set.Icc a b) := integrableOn_zero
    exact hz.congr_fun (fun x hx => (hdiv x hx).symm) measurableSet_Icc
  exact MeasureTheory.flux_zero_of_divergence_free (f := fieldFin β k)
    (f' := fun x => fderiv ℝ (fieldFin β k) x) (s := ∅) hle
    (Set.countable_empty) (continuousOn_fieldFin β k hbox) hd hi hdiv

end ZhangUnifiedField
