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

namespace ZhangUnifiedField

open MeasureTheory Metric

/-- **网格参数**：给定紧集 `K` 与 `δ > 0`，存在格点偏移 `a`、步长 `h` 与层数 `N`，
使 `K` 落在网格内部，且同一单元内两点距离小于 `δ`。 -/
theorem exists_grid_parameters {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : Fin 3 → ℝ) (h : ℝ) (N : ℕ), 0 < h ∧
      (∀ x ∈ K, ∀ i, 1 ≤ (x i - a i) / h ∧ (x i - a i) / h ≤ (N : ℝ)) ∧
      (∀ (k : Fin 3 → ℕ) (x y : Fin 3 → ℝ), x ∈ K →
        (∀ i, (k i : ℝ) ≤ (x i - a i) / h ∧ (x i - a i) / h ≤ (k i : ℝ) + 2) →
        (∀ i, (k i : ℝ) ≤ (y i - a i) / h ∧ (y i - a i) / h ≤ (k i : ℝ) + 2) →
        dist y x < δ) := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC'bound : ∀ x ∈ K, ‖x‖ ≤ C' := fun x hx => le_trans (hC x hx) (le_max_left _ _)
  -- 步长
  set h : ℝ := min (δ / (4 * Real.sqrt 3)) 1 with hh
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := by
    rw [Real.sqrt_pos]
    norm_num
  have hδ4 : 0 < δ / (4 * Real.sqrt 3) := by positivity
  have hhpos : 0 < h := lt_min hδ4 one_pos
  have hh1 : h ≤ 1 := min_le_right _ _
  have hhδ : h ≤ δ / (4 * Real.sqrt 3) := min_le_left _ _
  -- 偏移与层数
  set a : Fin 3 → ℝ := fun _ => -(C' + 3) with ha
  refine ⟨a, h, Nat.ceil (2 * (C' + 3) / h) + 1, hhpos, ?_, ?_⟩
  · -- K 落在网格内部
    intro x hx i
    have hxi : |x i| ≤ C' := by
      have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      have h2 : ‖x‖ ≤ C' := hC'bound x hx
      simpa [Real.norm_eq_abs] using le_trans h1 h2
    constructor
    · -- 下界
      have hnum : 3 ≤ x i - a i := by
        simp only [ha]
        have := abs_le.mp hxi
        linarith [this.1]
      have : 3 / h ≤ (x i - a i) / h := by
        rw [div_le_div_iff_of_pos_right hhpos]
        linarith
      have h3h : (3 : ℝ) ≤ 3 / h := by
        rw [le_div_iff₀ hhpos]
        nlinarith [hh1]
      linarith
    · -- 上界
      have hnum : x i - a i ≤ 2 * (C' + 3) := by
        simp only [ha]
        have := (abs_le.mp hxi).2
        linarith
      have hdiv : (x i - a i) / h ≤ 2 * (C' + 3) / h := by
        rw [div_le_div_iff_of_pos_right hhpos]
        exact hnum
      have hceil : 2 * (C' + 3) / h ≤ ((Nat.ceil (2 * (C' + 3) / h) + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (2 * (C' + 3) / h)
        push_cast
        linarith
      linarith
  · -- 同单元两点距离小于 δ
    intro k x y hx hxk hyk
    have hdist : dist y x ≤ 2 * h := by
      rw [dist_eq_norm]
      rw [pi_norm_le_iff_of_nonneg (by linarith [hhpos])]
      intro i
      have hb1 := (hxk i).1
      have hb2 := (hxk i).2
      have ha1 := (hyk i).1
      have ha2 := (hyk i).2
      -- 两边都夹在 [k i, k i + 2] 里
      have : |y i - x i| ≤ 2 * h := by
        have hscale : |(y i - a i) / h - (x i - a i) / h| ≤ 2 := by
          have h1 : (y i - a i) / h - (x i - a i) / h ≤ 2 := by linarith
          have h2 : -2 ≤ (y i - a i) / h - (x i - a i) / h := by linarith
          rw [abs_le]
          exact ⟨h2, h1⟩
        have heq : (y i - a i) / h - (x i - a i) / h = (y i - x i) / h := by
          field_simp
          ring
        rw [heq] at hscale
        rw [abs_div, abs_of_pos hhpos, div_le_iff₀ hhpos] at hscale
        linarith
      simpa [Real.norm_eq_abs] using this
    have h2h : 2 * h < δ := by
      have h1 : 2 * h ≤ 2 * (δ / (4 * Real.sqrt 3)) := by linarith [hhδ]
      have h2 : 2 * (δ / (4 * Real.sqrt 3)) < δ := by
        have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
        have hge : 1 < 2 * Real.sqrt 3 := by
          have h3 : (1 : ℝ) < Real.sqrt 3 := by
            rw [Real.lt_sqrt (by norm_num)]
            norm_num
          nlinarith
        rw [show 2 * (δ / (4 * Real.sqrt 3)) = δ / (2 * Real.sqrt 3) by ring]
        rw [div_lt_iff₀ hpos]
        calc δ = δ * 1 := by ring
          _ < δ * (2 * Real.sqrt 3) := mul_lt_mul_of_pos_left hge hδ
      linarith
    linarith

end ZhangUnifiedField
