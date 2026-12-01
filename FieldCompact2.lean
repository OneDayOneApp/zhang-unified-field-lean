import FieldCompact

/-!
# F4（完成）：任意避开奇点的紧支撑上的弱散度为零

把 `FieldWeak.weak_divergence_free_off_charge` 从单个盒子推广到
**任意紧支撑、且支撑避开电荷奇点**的 `C¹` 检验函数 `φ`：

  `∫ (∇φ)·E = 0`。

证明思路：

1. 紧支撑 `K = tsupport φ` 上 `Qsq > 0`，故存在管状邻域半径 `δ > 0`
   （`FieldCover.exists_cthickening_Qsq_pos`）；
2. 取网格参数 `a, h, N`（`FieldCover.exists_grid_parameters`），使 `K` 落在
   网格内部、且同一单元内任意两点距离 `< δ`；
3. 网格单位分解 `gridPsi3`（`GridPartition.sum_gridPsi3_eq_one`）把 `φ` 分解为
   有限个 `φ * gridPsi3 ...`，每块的支撑落在避开电荷的盒子里（或者恒为零）；
4. 逐块用弱形式得 `∫ ∇(φ*ψ)·E = 0`，再用
   `setIntegral_eq_integral_of_forall_compl_eq_zero` 把盒上积分换成全空间积分；
5. 用 `fderiv` 对有限和的线性、`integral_finsetSum` 与 `Finset.sum_comm`
   把所有项加起来即得。
-/

namespace ZhangUnifiedField

open MeasureTheory Metric Filter
open scoped BigOperators

/-- 三次嵌套求和与乘积下标求和之间的转换。 -/
theorem sum_prod3 (f : ℕ → ℕ → ℕ → ℝ) (s t u : Finset ℕ) :
    ((s ×ˢ t) ×ˢ u).sum (fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      = s.sum (fun a => t.sum (fun b => u.sum (fun c => f a b c))) := by
  rw [Finset.sum_product, Finset.sum_product]

/-- 若某个坐标落在单元闭盒之外（或边界上），则乘积帽在该点为零。 -/
theorem gridPsi3_eq_zero_of_coord_le {a : Fin 3 → ℝ} {h : ℝ} (hh : 0 < h)
    {k0 k1 k2 : ℕ} {y : Fin 3 → ℝ} {i : Fin 3}
    (hy : y i ≤ a i + (nat3 k0 k1 k2 i) * h ∨
      a i + ((nat3 k0 k1 k2 i) + 2) * h ≤ y i) :
    gridPsi3 a h k0 k1 k2 y = 0 := by
  rcases hy with hy | hy
  · have h1 : (y i - a i) / h ≤ (nat3 k0 k1 k2 i : ℝ) := by
      rw [div_le_iff₀ hh]
      linarith
    fin_cases i
    · exact gridPsi3_eq_zero_left a h k0 k1 k2 y h1
    · exact gridPsi3_eq_zero_mid a h k0 k1 k2 y h1
    · exact gridPsi3_eq_zero_right a h k0 k1 k2 y h1
  · have h2 : (nat3 k0 k1 k2 i : ℝ) + 2 ≤ (y i - a i) / h := by
      rw [le_div_iff₀ hh]
      linarith
    fin_cases i
    · exact gridPsi3_eq_zero_left_ge a h k0 k1 k2 y h2
    · exact gridPsi3_eq_zero_mid_ge a h k0 k1 k2 y h2
    · exact gridPsi3_eq_zero_right_ge a h k0 k1 k2 y h2

/-- **任意避开电荷的紧支撑上的弱散度为零**。

设 `φ` 是 `C¹` 检验函数，其（闭）支撑 `tsupport φ` 紧，且在其上 `Qsq β ≠ 0`
（即支撑避开电荷奇点），则

  `∫ (∇φ)·E = 0`，

其中 `E = fieldFin β k` 是避开奇点处的无散度场。 -/
theorem weak_divergence_free_off_charge_compact (β k : ℝ)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hK : IsCompact (tsupport φ))
    (havoid : ∀ x ∈ tsupport φ, 0 < Qsq β (ofFin x)) :
    ∫ x, ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i = 0 := by
  -- 1. 管状邻域半径与网格参数
  obtain ⟨δ, hδpos, hδ⟩ := exists_cthickening_Qsq_pos hK havoid
  obtain ⟨a, h, N, hh, hinterior, hcell⟩ := exists_grid_parameters hK hδpos
  -- 2. 网格下标、单元块、待求和的被积函数
  set S : Finset ((ℕ × ℕ) × ℕ) := (Finset.range N ×ˢ Finset.range N) ×ˢ Finset.range N with hS
  set F : ((ℕ × ℕ) × ℕ) → (Fin 3 → ℝ) → ℝ :=
    fun p x => φ x * gridPsi3 a h p.1.1 p.1.2 p.2 x with hF
  set B : ((ℕ × ℕ) × ℕ) → (Fin 3 → ℝ) → ℝ :=
    fun p x => ∑ i : Fin 3, (fderiv ℝ (F p) x) (Pi.single i 1) * fieldFin β k x i with hB
  -- 3. 每块的基本性质
  have hF_cont : ∀ p, ContDiff ℝ 1 (F p) := by
    intro p
    simp only [hF]
    exact hφ.mul (gridPsi3_contDiff a h p.1.1 p.1.2 p.2)
  have hF_subset : ∀ p, tsupport (F p) ⊆ tsupport φ := by
    intro p x hx
    have hx' : x ∈ tsupport (fun y => φ y * gridPsi3 a h p.1.1 p.1.2 p.2 y) := by
      simpa only [hF] using hx
    exact tsupport_mul_subset_left hx'
  have hF_compact : ∀ p, IsCompact (tsupport (F p)) := fun p =>
    IsCompact.of_isClosed_subset hK isClosed_closure (hF_subset p)
  have hF_avoid : ∀ p, ∀ x ∈ tsupport (F p), 0 < Qsq β (ofFin x) :=
    fun p x hx => havoid x (hF_subset p hx)
  have hF_int : ∀ p, Integrable (B p) := by
    intro p
    have h := integrable_deriv_mul_field β k (F p) (hF_cont p) (hF_compact p) (hF_avoid p)
    simpa only [hB] using h
  -- 4. 逐块积分不为零：每块的全空间积分为零
  have hcell_zero : ∀ p, ∫ x, B p x = 0 := by
    rintro ⟨⟨k0, k1⟩, k2⟩
    let lo : Fin 3 → ℝ := fun i => a i + (nat3 k0 k1 k2 i) * h
    let hi : Fin 3 → ℝ := fun i => a i + ((nat3 k0 k1 k2 i) + 2) * h
    -- 闭盒外 `gridPsi3` 为零
    have hψzero : ∀ y, y ∉ Set.Icc lo hi → gridPsi3 a h k0 k1 k2 y = 0 := by
      intro y hy
      have h' : ∃ i, y i ≤ lo i ∨ hi i ≤ y i := by
        by_contra hcon
        simp only [not_exists, not_or, not_le] at hcon
        exact hy (by
          rw [Set.mem_Icc]
          exact ⟨fun i => le_of_lt (hcon i).1, fun i => le_of_lt (hcon i).2⟩)
      obtain ⟨i, hi' | hi'⟩ := h'
      · exact gridPsi3_eq_zero_of_coord_le hh (Or.inl hi')
      · exact gridPsi3_eq_zero_of_coord_le hh (Or.inr hi')
    by_cases hmeet : (Set.Icc lo hi ∩ tsupport φ).Nonempty
    · -- 情形 A：单元与支撑相交，盒子避开电荷，用弱形式
      obtain ⟨y0, hy0box, hy0K⟩ := hmeet
      have hbox : ∀ x ∈ Set.Icc lo hi, 0 < Qsq β (ofFin x) := by
        intro x hx
        have hxc : ∀ i, (nat3 k0 k1 k2 i : ℝ) ≤ (x i - a i) / h ∧
            (x i - a i) / h ≤ (nat3 k0 k1 k2 i : ℝ) + 2 :=
          (mem_Icc_cell_iff hh k0 k1 k2 x).mp hx
        have hyc : ∀ i, (nat3 k0 k1 k2 i : ℝ) ≤ (y0 i - a i) / h ∧
            (y0 i - a i) / h ≤ (nat3 k0 k1 k2 i : ℝ) + 2 :=
          (mem_Icc_cell_iff hh k0 k1 k2 y0).mp hy0box
        exact hδ x ⟨y0, hy0K, hcell (nat3 k0 k1 k2) y0 x hy0K hyc hxc⟩
      have hle : lo ≤ hi := by
        intro i
        have h1 : ((nat3 k0 k1 k2 i : ℕ) : ℝ) ≤ ((nat3 k0 k1 k2 i : ℕ) : ℝ) + 2 := by linarith
        have h2 : ((nat3 k0 k1 k2 i : ℕ) : ℝ) * h ≤
            (((nat3 k0 k1 k2 i : ℕ) : ℝ) + 2) * h :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hh)
        show a i + (nat3 k0 k1 k2 i : ℝ) * h ≤ a i + ((nat3 k0 k1 k2 i : ℝ) + 2) * h
        linarith
      have hsupp : ∀ x, x ∉ Set.pi Set.univ (fun i => Set.Ioo (lo i) (hi i)) →
          F ⟨⟨k0, k1⟩, k2⟩ x = 0 := by
        intro x hx
        have h' : ∃ i, x i ≤ lo i ∨ hi i ≤ x i := by
          by_contra hcon
          simp only [not_exists, not_or, not_le] at hcon
          exact hx (by
            rw [Set.mem_pi]
            intro i _
            exact (Set.mem_Ioo).mpr ⟨(hcon i).1, (hcon i).2⟩)
        obtain ⟨i, hi' | hi'⟩ := h'
        · have hψ : gridPsi3 a h k0 k1 k2 x = 0 := gridPsi3_eq_zero_of_coord_le hh (Or.inl hi')
          simp only [hF]
          rw [hψ, mul_zero]
        · have hψ : gridPsi3 a h k0 k1 k2 x = 0 := gridPsi3_eq_zero_of_coord_le hh (Or.inr hi')
          simp only [hF]
          rw [hψ, mul_zero]
      have hw := weak_divergence_free_off_charge hle β k hbox (F ⟨⟨k0, k1⟩, k2⟩)
        (hF_cont _) hsupp
      -- 盒上积分 = 全空间积分
      have hconv : ∫ x, B ⟨⟨k0, k1⟩, k2⟩ x =
          ∫ x in Set.Icc lo hi, B ⟨⟨k0, k1⟩, k2⟩ x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero
          (f := B ⟨⟨k0, k1⟩, k2⟩) (s := Set.Icc lo hi) ?_).symm
        intro x hx
        have hopen : (Set.Icc lo hi)ᶜ ∈ nhds x := isClosed_Icc.isOpen_compl.mem_nhds hx
        have hz : F ⟨⟨k0, k1⟩, k2⟩ =ᶠ[nhds x] 0 := by
          filter_upwards [hopen] with y hy
          have hψ : gridPsi3 a h k0 k1 k2 y = 0 := hψzero y hy
          show φ y * gridPsi3 a h k0 k1 k2 y = (0 : ℝ)
          rw [hψ, mul_zero]
        have hfd : fderiv ℝ (F ⟨⟨k0, k1⟩, k2⟩) x = 0 := by
          rw [hz.fderiv_eq]
          simp
        simp only [hB, hfd]
        simp
      rw [hconv]
      simpa only [hB] using hw
    · -- 情形 B：单元与支撑不交，整块恒为零
      have hFzero : F ⟨⟨k0, k1⟩, k2⟩ = 0 := by
        funext x
        by_cases hx : x ∈ Set.Icc lo hi
        · have hxK : x ∉ tsupport φ := fun hxK => hmeet ⟨x, hx, hxK⟩
          have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          show φ x * gridPsi3 a h k0 k1 k2 x = (0 : ℝ)
          rw [hφx, zero_mul]
        · have hψ : gridPsi3 a h k0 k1 k2 x = 0 := hψzero x hx
          show φ x * gridPsi3 a h k0 k1 k2 x = (0 : ℝ)
          rw [hψ, mul_zero]
      simp only [hB]
      rw [hFzero]
      simp [fderiv_zero]
  -- 5. 单位分解：`φ = Σ_块 φ * gridPsi3`
  have hφ_eq : ∀ y, φ y = S.sum (fun p => F p y) := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · have hyb := hinterior y hy
      rw [hS]
      simp only [hF]
      rw [← Finset.mul_sum]
      rw [sum_prod3 (fun k0 k1 k2 => gridPsi3 a h k0 k1 k2 y) (Finset.range N)
        (Finset.range N) (Finset.range N)]
      rw [sum_gridPsi3_eq_one a h N y (hyb 0).1 (hyb 0).2 (hyb 1).1 (hyb 1).2
        (hyb 2).1 (hyb 2).2]
      ring
    · have hφy : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hS]
      simp only [hF]
      rw [hφy]
      simp
  -- 6. 逐点分解被积函数
  have hpoint : ∀ x, (∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i) =
      S.sum (fun p => B p x) := by
    intro x
    have hφ_eq' : φ = fun y => S.sum (fun p => F p y) := funext hφ_eq
    have hfd : fderiv ℝ φ x = S.sum (fun p => fderiv ℝ (F p) x) := by
      rw [hφ_eq']
      have hsum_eq : (fun y => ∑ p ∈ S, F p y) = ∑ p ∈ S, F p :=
        funext (fun y => (Finset.sum_apply y S F).symm)
      rw [hsum_eq]
      exact fderiv_sum (fun p _ => ((hF_cont p).differentiable (by norm_num)).differentiableAt)
    rw [hfd]
    simp only [sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- 7. 汇总
  have hcongr : ∫ x, (∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i) =
      ∫ x, S.sum (fun p => B p x) := integral_congr_ae (Eventually.of_forall hpoint)
  rw [hcongr, integral_finsetSum S (f := B) (fun p _ => hF_int p)]
  exact Finset.sum_eq_zero (fun p _ => hcell_zero p)

end ZhangUnifiedField
