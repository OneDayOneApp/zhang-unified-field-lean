import Bump
import FieldWeak

/-!
# F3：紧集到奇点集的正距离

若紧集 `K` 上处处 `Qsq > 0`，则 `K` 的某个管状邻域上也处处 `Qsq > 0`。

证明：`U = {Qsq > 0}` 是开集、`K ⊆ U`、`K` 紧，由
`IsCompact.exists_cthickening_subset_open` 得到 `δ > 0` 使 `cthickening δ K ⊆ U`。
-/

namespace ZhangUnifiedField

open MeasureTheory Metric

/-- `x ↦ Qsq β (ofFin x)` 连续。 -/
theorem continuous_Qsq_ofFin (β : ℝ) :
    Continuous (fun x : Fin 3 → ℝ => Qsq β (ofFin x)) := by
  have hof : Continuous (fun x : Fin 3 → ℝ => ofFin x) := by
    unfold ofFin
    fun_prop
  exact (contDiff_Qsq β).continuous.comp hof

/-- 紧集上 `Qsq` 为正 ⇒ 其某个管状邻域上为正。 -/
theorem exists_cthickening_Qsq_pos {β : ℝ} {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (havoid : ∀ x ∈ K, 0 < Qsq β (ofFin x)) :
    ∃ δ > 0, ∀ x, (∃ y ∈ K, dist x y < δ) → 0 < Qsq β (ofFin x) := by
  set U : Set (Fin 3 → ℝ) := {x | 0 < Qsq β (ofFin x)} with hU
  have hUopen : IsOpen U := isOpen_Ioi.preimage (continuous_Qsq_ofFin β)
  have hsub : K ⊆ U := havoid
  obtain ⟨δ, hδ, hct⟩ := hK.exists_cthickening_subset_open hUopen hsub
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  obtain ⟨y, hyK, hxy⟩ := hx
  have hmem : x ∈ cthickening δ K := by
    rw [mem_cthickening_iff]
    calc infEDist x K ≤ edist x y := infEDist_le_edist_of_mem hyK
      _ = ENNReal.ofReal (dist x y) := edist_dist x y
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hxy.le
  exact hct hmem

end ZhangUnifiedField
