import FieldBox

/-!
# 弱形式：电荷之外零散度（P2-13 (d) 的入口）

`div E = 0` 的分布形式是：对支撑在电荷之外的检验函数 `φ`，`∫ ∇φ·E = 0`。

本文件给出：

* `fderiv_smul_field`：乘积法则；
* `div_smul_field`：`div (φ·E) = φ·div E + ∇φ·E`；
* `weak_divergence_free_off_charge`：盒子与电荷不相交时，`∫ ∇φ·E = 0`。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 乘积法则。 -/
theorem fderiv_smul_field (φ : (Fin 3 → ℝ) → ℝ) (E : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {x : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ x) (hE : DifferentiableAt ℝ E x) :
    fderiv ℝ (φ • E) x =
      φ x • fderiv ℝ E x + (fderiv ℝ φ x).smulRight (E x) :=
  (hφ.hasFDerivAt.smul hE.hasFDerivAt).fderiv

/-- 散度分解：`div (φ·E) = φ·div E + ∇φ·E`。 -/
theorem div_smul_field (φ : (Fin 3 → ℝ) → ℝ) (E : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {x : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ x) (hE : DifferentiableAt ℝ E x) :
    (∑ i : Fin 3, (fderiv ℝ (φ • E) x) (Pi.single i 1) i) =
      φ x * (∑ i : Fin 3, (fderiv ℝ E x) (Pi.single i 1) i) +
        ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * E x i := by
  rw [fderiv_smul_field φ E hφ hE]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_apply]
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- 盒子内部 ⊂ 盒子。 -/
theorem mem_Icc_of_mem_pi_Ioo {a b x : Fin 3 → ℝ}
    (hx : x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) : x ∈ Set.Icc a b := by
  rw [Set.mem_Icc]
  exact ⟨fun i => le_of_lt (hx i (Set.mem_univ i)).1,
    fun i => le_of_lt (hx i (Set.mem_univ i)).2⟩

/-- 远离电荷的盒子上，电场对“支撑在盒子内部”的检验函数的弱散度为零：
`∫ ∇φ·E = 0`。 -/
theorem weak_divergence_free_off_charge {a b : Fin 3 → ℝ} (hle : a ≤ b) (β k : ℝ)
    (hbox : ∀ x ∈ Set.Icc a b, 0 < Qsq β (ofFin x))
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφsupp : ∀ x, x ∉ Set.pi Set.univ (fun i => Set.Ioo (a i) (b i)) → φ x = 0) :
    ∫ x in Set.Icc a b, ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i = 0 := by
  set F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := φ • fieldFin β k with hF
  set F' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    fun x => φ x • fderiv ℝ (fieldFin β k) x + (fderiv ℝ φ x).smulRight (fieldFin β k x) with hF'
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφc : Continuous φ := hφ.continuous
  have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  -- 内部点上 `F` 可微，且导数为 `F'`
  have hFd : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      HasFDerivAt F (F' x) x := by
    intro x hx
    have hxbox := mem_Icc_of_mem_pi_Ioo hx.1
    have hEd : DifferentiableAt ℝ (fieldFin β k) x :=
      (hasFDerivAt_fieldFin β k (hbox x hxbox)).differentiableAt
    have hφx : DifferentiableAt ℝ φ x := hφd.differentiableAt
    have h := hφx.hasFDerivAt.smul hEd.hasFDerivAt
    simpa only [F, hF'] using h
  -- 连续性
  have hFc : ContinuousOn F (Set.Icc a b) := by
    have hE : ContinuousOn (fieldFin β k) (Set.Icc a b) := continuousOn_fieldFin β k hbox
    have h := hφc.continuousOn.smul hE
    simpa only [F] using h
  -- 逐点：`div F' = ∇φ·E`（因为 `div E = 0`）
  have hpt : ∀ x ∈ Set.Icc a b,
      (∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i) =
        ∑ i : Fin 3, (F' x) (Pi.single i 1) i := by
    intro x hx
    have hEd : DifferentiableAt ℝ (fieldFin β k) x :=
      (hasFDerivAt_fieldFin β k (hbox x hx)).differentiableAt
    have hφx : DifferentiableAt ℝ φ x := hφd.differentiableAt
    have hdd : fderiv ℝ (φ • fieldFin β k) x = F' x :=
      fderiv_smul_field φ (fieldFin β k) hφx hEd
    have hdiv' := div_smul_field φ (fieldFin β k) hφx hEd
    have htr : (∑ i : Fin 3, (fderiv ℝ (fieldFin β k) x) (Pi.single i 1) i) = 0 :=
      fderiv_trace_fieldFin β k (hbox x hx)
    rw [htr, mul_zero, zero_add] at hdiv'
    rw [← hdd]
    exact hdiv'.symm
  -- 可积性
  have hcont : ContinuousOn
      (fun x => ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i) (Set.Icc a b) := by
    have hE : ContinuousOn (fieldFin β k) (Set.Icc a b) := continuousOn_fieldFin β k hbox
    refine continuousOn_finsetSum Finset.univ ?_
    intro i _
    have h1 : Continuous (fun x : Fin 3 → ℝ => (fderiv ℝ φ x) (Pi.single i 1)) :=
      hdf.clm_apply continuous_const
    exact h1.continuousOn.mul ((continuous_apply i).comp_continuousOn hE)
  have hHi : IntegrableOn (fun x => ∑ i, F' x (Pi.single i 1) i) (Set.Icc a b) := by
    have hbase : IntegrableOn
        (fun x => ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i)
        (Set.Icc a b) := hcont.integrableOn_compact isCompact_Icc
    exact hbase.congr_fun hpt measurableSet_Icc
  -- 散度定理
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable (E := ℝ) (a := a) (b := b)
    hle F F' ∅ Set.countable_empty hFc hFd hHi
  -- 面通量为零：`φ` 在每个面上为零
  have hface : ∀ i : Fin 3,
      (∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (b i) x) i) -
        ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (a i) x) i = 0 := by
    intro i
    have hzero_b : (∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        F (Fin.insertNth i (b i) x) i) = 0 := by
      have hfun : ∀ x ∈ Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (b i) x) i = 0 := by
        intro x _
        have hnot : Fin.insertNth i (b i) x ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) := by
          intro hin
          have hmem := hin i (Set.mem_univ i)
          rw [Fin.insertNth_apply_same] at hmem
          exact absurd hmem.2 (lt_irrefl _)
        have hz : φ (Fin.insertNth i (b i) x) = 0 := hφsupp _ hnot
        simp [F, hz]
      rw [setIntegral_congr_fun measurableSet_Icc hfun]
      simp
    have hzero_a : (∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        F (Fin.insertNth i (a i) x) i) = 0 := by
      have hfun : ∀ x ∈ Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (a i) x) i = 0 := by
        intro x _
        have hnot : Fin.insertNth i (a i) x ∉ Set.pi Set.univ (fun j => Set.Ioo (a j) (b j)) := by
          intro hin
          have hmem := hin i (Set.mem_univ i)
          rw [Fin.insertNth_apply_same] at hmem
          exact absurd hmem.1 (lt_irrefl _)
        have hz : φ (Fin.insertNth i (a i) x) = 0 := hφsupp _ hnot
        simp [F, hz]
      rw [setIntegral_congr_fun measurableSet_Icc hfun]
      simp
    rw [hzero_b, hzero_a, sub_zero]
  have hsum_zero : (∑ i : Fin 3,
      ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (b i) x) i) -
        ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          F (Fin.insertNth i (a i) x) i)) = 0 := by
    simp [hface]
  rw [hsum_zero] at hdiv
  rw [show (∫ x in Set.Icc a b, ∑ i, F' x (Pi.single i 1) i) =
      ∫ x in Set.Icc a b, ∑ i : Fin 3,
        (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i from
    setIntegral_congr_fun measurableSet_Icc (fun x hx => (hpt x hx).symm)] at hdiv
  exact hdiv

end ZhangUnifiedField
