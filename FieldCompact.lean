import FieldCover

/-!
# F4：弱形式推广到任意避开奇点的紧支撑

把 `FieldWeak.weak_divergence_free_off_charge`（单个盒子、避开电荷）推广到

> 任意紧支撑、且支撑与奇点集不交的 `C¹` 检验函数 `φ`：
> `∫ (∇φ)·E = 0`。

做法：紧集有正管状邻域（`FieldCover.exists_cthickening_Qsq_pos`），
用网格参数（`FieldCover.exists_grid_parameters`）把支撑切成有限多块，
每块落在避开电荷的盒子里，逐块用弱形式，最后求和。
-/

namespace ZhangUnifiedField

open MeasureTheory Metric Filter

/-- 电场在 `{0 < Qsq}` 上连续（集合版）。 -/
theorem continuousOn_fieldFin_region (β k : ℝ) :
    ContinuousOn (fieldFin β k) {x : Fin 3 → ℝ | 0 < Qsq β (ofFin x)} := by
  rw [fieldFin_eq_comp]
  have h1 : ContinuousOn (fieldCoords β k) {q : Coords3 | 0 < Qsq β q} :=
    continuousOn_fieldCoords β k
  have h2 : Continuous (fun v : Fin 3 → ℝ => ofFinL v) := ofFinL.continuous
  have h3 : Set.MapsTo (fun v : Fin 3 → ℝ => ofFinL v)
      {x : Fin 3 → ℝ | 0 < Qsq β (ofFin x)} {q : Coords3 | 0 < Qsq β q} := by
    intro x hx
    simpa [ofFinL_apply] using hx
  have h4 := h1.comp h2.continuousOn h3
  exact toFinL.continuous.comp_continuousOn h4

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory Metric Filter

/-- 若 `f` 的支撑避开奇点，则 `(∇f)·E` 的坐标和连续。 -/
theorem continuous_deriv_mul_field (β k : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hK : IsCompact (tsupport f))
    (havoid : ∀ x ∈ tsupport f, 0 < Qsq β (ofFin x)) :
    Continuous (fun x => ∑ i : Fin 3, (fderiv ℝ f x) (Pi.single i 1) * fieldFin β k x i) := by
  have hSopen : IsOpen {x : Fin 3 → ℝ | 0 < Qsq β (ofFin x)} :=
    isOpen_Ioi.preimage (continuous_Qsq_ofFin β)
  have hKclosed : IsClosed (tsupport f) := hK.isClosed
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : 0 < Qsq β (ofFin x)
  · have hE : ContinuousAt (fieldFin β k) x :=
      (continuousOn_fieldFin_region β k).continuousAt (hSopen.mem_nhds hx)
    exact tendsto_finsetSum Finset.univ (fun i _ =>
      ((hD.continuousAt.clm_apply continuousAt_const).mul
        ((continuous_apply i).continuousAt.comp hE)).tendsto)
  · have hxout : x ∉ tsupport f := fun hmem => hx (havoid x hmem)
    have hU : (tsupport f)ᶜ ∈ nhds x := hKclosed.isOpen_compl.mem_nhds hxout
    have hev : (fun y => ∑ i : Fin 3,
        (fderiv ℝ f y) (Pi.single i 1) * fieldFin β k y i) =ᶠ[nhds x] 0 := by
      filter_upwards [hU] with y hy
      have hyU : y ∉ tsupport f := hy
      have hzero : f =ᶠ[nhds y] 0 := by
        filter_upwards [hKclosed.isOpen_compl.mem_nhds hyU] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hfd : fderiv ℝ f y = 0 := by
        rw [hzero.fderiv_eq]
        simp
      simp [hfd]
    exact (continuousAt_const).congr hev.symm

/-- `(∇f)·E` 的坐标和在紧支撑、避开奇点时可积。 -/
theorem integrable_deriv_mul_field (β k : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hK : IsCompact (tsupport f))
    (havoid : ∀ x ∈ tsupport f, 0 < Qsq β (ofFin x)) :
    Integrable (fun x => ∑ i : Fin 3, (fderiv ℝ f x) (Pi.single i 1) * fieldFin β k x i) := by
  set g : (Fin 3 → ℝ) → ℝ :=
    fun x => ∑ i : Fin 3, (fderiv ℝ f x) (Pi.single i 1) * fieldFin β k x i with hg
  have hcont : Continuous g := continuous_deriv_mul_field β k f hf hK havoid
  have hsupp : HasCompactSupport g := by
    show IsCompact (tsupport g)
    refine IsCompact.of_isClosed_subset hK isClosed_closure ?_
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxf
    have hzero : f =ᶠ[nhds x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxf] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hfd : fderiv ℝ f x = 0 := by
      rw [hzero.fderiv_eq]
      simp
    exact hx (by simp [hg, hfd])
  exact hcont.integrable_of_hasCompactSupport hsupp

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory Metric Filter

/-- 三个自然数组成的三元坐标。 -/
def nat3 (k0 k1 k2 : ℕ) : Fin 3 → ℕ := ![k0, k1, k2]

@[simp] theorem nat3_zero (k0 k1 k2 : ℕ) : nat3 k0 k1 k2 0 = k0 := rfl
@[simp] theorem nat3_one (k0 k1 k2 : ℕ) : nat3 k0 k1 k2 1 = k1 := rfl
@[simp] theorem nat3_two (k0 k1 k2 : ℕ) : nat3 k0 k1 k2 2 = k2 := rfl

/-- 网格单元的坐标表示与乘积帽一致。 -/
theorem gridPsi3_eq_prod (a : Fin 3 → ℝ) (h : ℝ) (k0 k1 k2 : ℕ) (x : Fin 3 → ℝ) :
    gridPsi3 a h k0 k1 k2 x = ∏ i : Fin 3, hat (nat3 k0 k1 k2 i : ℤ) ((x i - a i) / h) := by
  unfold gridPsi3
  rw [Fin.prod_univ_three]
  simp [nat3]

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory Metric Filter

/-- 单元盒的端点与缩放坐标一致。 -/
theorem mem_Icc_cell_iff {a : Fin 3 → ℝ} {h : ℝ} (hh : 0 < h) (k0 k1 k2 : ℕ) (y : Fin 3 → ℝ) :
    y ∈ Set.Icc (fun i => a i + (nat3 k0 k1 k2 i) * h)
        (fun i => a i + ((nat3 k0 k1 k2 i) + 2) * h)
      ↔ ∀ i, (nat3 k0 k1 k2 i : ℝ) ≤ (y i - a i) / h ∧
          (y i - a i) / h ≤ (nat3 k0 k1 k2 i : ℝ) + 2 := by
  rw [Set.mem_Icc]
  constructor
  · intro h i
    have h1 := h.1 i
    have h2 := h.2 i
    constructor
    · rw [le_div_iff₀ hh]; linarith
    · rw [div_le_iff₀ hh]; linarith
  · intro h
    constructor
    · intro i
      have := (h i).1
      rw [le_div_iff₀ hh] at this
      linarith
    · intro i
      have := (h i).2
      rw [div_le_iff₀ hh] at this
      linarith

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory Metric Filter

/-- 乘积帽非零 ⇒ 每个坐标都在开单元内。 -/
theorem gridPsi3_ne_zero_coords {a : Fin 3 → ℝ} {h : ℝ} {k0 k1 k2 : ℕ} {x : Fin 3 → ℝ}
    (hne : gridPsi3 a h k0 k1 k2 x ≠ 0) (i : Fin 3) :
    (nat3 k0 k1 k2 i : ℝ) < (x i - a i) / h ∧ (x i - a i) / h < (nat3 k0 k1 k2 i : ℝ) + 2 := by
  rw [gridPsi3_eq_prod] at hne
  have hfac : hat (nat3 k0 k1 k2 i : ℤ) ((x i - a i) / h) ≠ 0 := by
    intro hz
    exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  constructor
  · by_contra hle
    push_neg at hle
    exact hfac (hat_eq_zero_of_le hle)
  · by_contra hle
    push_neg at hle
    exact hfac (hat_eq_zero_of_ge hle)

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory Metric Filter
