import GaussDelta
import CoulombEuclid
import EuclidTransport

/-!
# GaussCoefficient：各向异性库仑场弱散度的精确系数

主定理 `grad_dot_field_integral`：

```
∫ ∇φ · E = −(4πk/(1−β²)) φ(0),        E = fieldFin β k
```

证明路线（与 `GaussDelta.lean` 文件头所记的路线 (e) 一致）：

令 `s = √(1−β²)`, `T = Tmap s = diag(1,s,s)`（`det T = s²`，见 `Tmap_det`）。
由 `GaussDelta.fieldFin_eq_sqrt_sum`：

```
fieldFin β k x i = k xᵢ / ‖T x‖₂³
```

做线性换元 `x = T⁻¹ u`（`dx = du/s²`，见 `GaussDelta.integral_comp_linearMap`），
则核变成**各向同性**库仑核 `u/‖u‖₂³`，且梯度按 `T⁻ᵀ = T⁻¹` 变换；于是

```
∫ ∇φ · E = (k/s²) ∫ ∇ψ(u) · u/‖u‖₂³ du ,      ψ = φ ∘ T⁻¹
```

再把 `Fin 3 → ℝ` 上的积分经 `EuclidTransport.integral_fin_to_euclid` 搬到
`EuclideanSpace ℝ (Fin 3)`，套用 `CoulombEuclid.coulomb_laplacian_euclid`
得到 `−4π ψ(0)`，最后 `ψ(0) = φ(0)`、`s² = 1−β²` 收尾。

本文件只新增内容，不改动任何既有文件；不使用 `sorry`，不新增公理。
-/

namespace ZhangUnifiedField

noncomputable section

open MeasureTheory Measure Metric Filter
open scoped ENNReal Topology Real BigOperators

/-! ## 第一部分：`Tmap` 的复合与逆 -/

/-- `Tmap` 的复合：`T(s) ∘ T(t) = T(s * t)`。 -/
theorem Tmap_mul_Tmap (s t : ℝ) (x : Fin 3 → ℝ) :
    Tmap s (Tmap t x) = Tmap (s * t) x := by
  funext i
  rw [Tmap_apply, Tmap_apply, Tmap_apply]
  by_cases h : i = 0 <;> simp [h, mul_assoc]

/-- `T(1)` 是恒等。 -/
theorem Tmap_one_apply (x : Fin 3 → ℝ) : Tmap 1 x = x := by
  funext i
  rw [Tmap_apply]
  simp

/-- `T(s)` 与 `T(s⁻¹)` 互逆（左）。 -/
theorem Tmap_inv_Tmap {s : ℝ} (hs : s ≠ 0) (x : Fin 3 → ℝ) :
    Tmap s (Tmap s⁻¹ x) = x := by
  rw [Tmap_mul_Tmap, mul_inv_cancel₀ hs, Tmap_one_apply]

/-- `T(s)` 与 `T(s⁻¹)` 互逆（右）。 -/
theorem Tmap_inv_Tmap' {s : ℝ} (hs : s ≠ 0) (x : Fin 3 → ℝ) :
    Tmap s⁻¹ (Tmap s x) = x := by
  rw [Tmap_mul_Tmap, inv_mul_cancel₀ hs, Tmap_one_apply]

/-- `T(s⁻¹)` 作用在标准基向量上仍是一个（按坐标缩放的）标准基向量。 -/
theorem Tmap_inv_single (s : ℝ) (i : Fin 3) :
    Tmap s⁻¹ (Pi.single i 1) =
      (if i = 0 then (1 : ℝ) else s⁻¹) • (Pi.single i 1 : Fin 3 → ℝ) := by
  funext j
  rw [Tmap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · simp [h]
  · rw [Pi.single_eq_of_ne h]
    simp

/-! ## 第二部分：`Fin 3 → ℝ` 与 `EuclideanSpace ℝ (Fin 3)` 之间的线性映射 -/

/-- `WithLp.ofLp`（即 `EuclideanSpace` 到坐标函数的“去包装”映射）作为连续线性映射。 -/
def ofLpCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap

/-- `ofLpCLM` 的逐点公式。 -/
theorem ofLpCLM_apply (y : EuclideanSpace ℝ (Fin 3)) :
    ofLpCLM y = WithLp.ofLp y := rfl

/-- `ofLpCLM` 作用在标准基向量上。 -/
theorem ofLpCLM_single (i : Fin 3) (c : ℝ) :
    ofLpCLM (EuclideanSpace.single i c) = Pi.single i c := by
  rw [ofLpCLM_apply]
  exact PiLp.ofLp_single (β := fun _ : Fin 3 => ℝ) 2 i c

/-- 关键线性映射 `L = T⁻¹ ∘ ofLp`：`EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)`，
`y ↦ T⁻¹ y`（把 `y` 视为坐标向量）。 -/
def Lmap (s : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.toContinuousLinearMap (Tmap s⁻¹)).comp ofLpCLM

/-- `Lmap` 的逐点公式。 -/
theorem Lmap_apply (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Lmap s y = Tmap s⁻¹ (WithLp.ofLp y) := by
  simp [Lmap, ofLpCLM_apply]

/-- `Lmap` 作用在标准基向量上。 -/
theorem Lmap_single (s : ℝ) (i : Fin 3) :
    Lmap s (EuclideanSpace.single i 1) =
      (if i = 0 then (1 : ℝ) else s⁻¹) • (Pi.single i 1 : Fin 3 → ℝ) := by
  rw [Lmap_apply]
  have h : WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 :=
    PiLp.ofLp_single 2 i 1
  rw [h, Tmap_inv_single]

/-- 换元后的标量函数 `ψ = φ ∘ T⁻¹`（定义在欧氏空间上）。 -/
abbrev psiE (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun y => φ (Lmap s y)

/-- `ψ` 的逐点公式。 -/
theorem psiE_apply (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    psiE φ s y = φ (Lmap s y) := rfl

/-- 在 `WithLp.toLp 2 u` 处，`ψ` 的值是 `φ (T⁻¹ u)`。 -/
theorem psiE_toLp (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (u : Fin 3 → ℝ) :
    psiE φ s (WithLp.toLp 2 u) = φ (Tmap s⁻¹ u) := by
  rw [psiE_apply, Lmap_apply, EuclidTransport.ofLp_toLp_eq]

/-- `Lmap` 在原点取零。 -/
theorem Lmap_zero (s : ℝ) : Lmap s (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero (Lmap s)

/-- 原点处 `ψ(0) = φ(0)`。 -/
theorem psiE_zero (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) : psiE φ s 0 = φ 0 := by
  show φ (Lmap s 0) = φ 0
  rw [Lmap_zero]

/-- `Lmap` 是同胚（其逆为 `x ↦ toLp (T x)`）。 -/
def Lhomeo (s : ℝ) (hs : s ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 3 → ℝ) where
  toFun := fun y => Lmap s y
  invFun := fun x => WithLp.toLp 2 (Tmap s x)
  left_inv := by
    intro y
    show WithLp.toLp 2 (Tmap s (Lmap s y)) = y
    rw [Lmap_apply, Tmap_inv_Tmap hs]
  right_inv := by
    intro x
    show Lmap s (WithLp.toLp 2 (Tmap s x)) = x
    rw [Lmap_apply, EuclidTransport.ofLp_toLp_eq, Tmap_inv_Tmap' hs]
  continuous_toFun := (Lmap s).continuous
  continuous_invFun :=
    (EuclidTransport.toLpCLM.comp (LinearMap.toContinuousLinearMap (Tmap s))).continuous

/-- `ψ` 保持 `C¹`。 -/
theorem contDiff_psiE (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (psiE φ s) := by
  have hL : ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin 3) => Lmap s y := (Lmap s).contDiff
  have h := hφ.comp hL
  have heq : (φ ∘ fun y : EuclideanSpace ℝ (Fin 3) => Lmap s y) = psiE φ s := by
    funext y
    rfl
  rwa [heq] at h

/-- `ψ` 保持紧支撑。 -/
theorem hasCompactSupport_psiE (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (hs : s ≠ 0)
    (hK : HasCompactSupport φ) : HasCompactSupport (psiE φ s) := by
  have h := hK.comp_homeomorph (Lhomeo s hs)
  have heq : (φ ∘ ⇑(Lhomeo s hs)) = psiE φ s := by
    funext y
    rfl
  rwa [heq] at h

/-! ## 第三部分：链式法则与坐标公式 -/

/-- `ψ = φ ∘ L` 的链式法则。 -/
theorem fderiv_psiE (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (hφ : ContDiff ℝ 1 φ)
    {y : EuclideanSpace ℝ (Fin 3)} :
    fderiv ℝ (psiE φ s) y = (fderiv ℝ φ (Lmap s y)).comp (Lmap s) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h := ((hφd (Lmap s y)).hasFDerivAt.comp y (Lmap s).hasFDerivAt).fderiv
  have heq : (φ ∘ ⇑(Lmap s)) = psiE φ s := by
    funext x
    rfl
  rwa [heq] at h

/-- `ψ` 沿标准基方向的导数，用 `φ` 在 `T⁻¹ u` 处的导数表出。 -/
theorem fderiv_psiE_single (φ : (Fin 3 → ℝ) → ℝ) (s : ℝ) (hφ : ContDiff ℝ 1 φ)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) =
      (if i = 0 then (1 : ℝ) else s⁻¹) * (fderiv ℝ φ (Tmap s⁻¹ u)) (Pi.single i 1) := by
  rw [fderiv_psiE φ s hφ]
  rw [ContinuousLinearMap.comp_apply, Lmap_single, map_smul, smul_eq_mul]
  have hLu : Lmap s (WithLp.toLp 2 u) = Tmap s⁻¹ u := by
    rw [Lmap_apply, EuclidTransport.ofLp_toLp_eq]
  rw [hLu]

/-- 欧氏范数在坐标下的公式：`‖toLp u‖ = √(∑ uᵢ²)`。 -/
theorem norm_toLp_eq (u : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (∑ i : Fin 3, u i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  have h' : (∑ i : Fin 3, ‖WithLp.ofLp (WithLp.toLp 2 u) i‖ ^ 2)
      = ∑ i : Fin 3, u i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [EuclidTransport.ofLp_toLp_eq]
    simp
  rw [h']

/-! ## 第四部分：被积函数的可测性 -/

/-- `fieldFin` 的单个分量可测。 -/
theorem measurable_fieldFin (β k : ℝ) (i : Fin 3) :
    Measurable fun x : Fin 3 → ℝ => fieldFin β k x i := by
  have hfun : (fun x : Fin 3 → ℝ => fieldFin β k x i)
      = fun x => k * x i / (Qsq β (ofFin x) * Real.sqrt (Qsq β (ofFin x))) := by
    funext x
    rw [fieldFin_apply]
    rfl
  rw [hfun]
  have hQ : Measurable fun x : Fin 3 → ℝ => Qsq β (ofFin x) := by
    have hc : Continuous fun x : Fin 3 → ℝ => Qsq β (ofFin x) := by
      have heq : (fun x : Fin 3 → ℝ => Qsq β (ofFin x))
          = fun x => x 0 ^ 2 + (1 - β ^ 2) * (x 1 ^ 2 + x 2 ^ 2) := by
        funext x
        simp [Qsq, ofFin]
      rw [heq]
      fun_prop
    exact hc.measurable
  exact Measurable.div (measurable_const.mul (continuous_apply i).measurable)
    (hQ.mul hQ.sqrt)

/-- 配对函数 `x ↦ ∑ᵢ ∂ᵢφ(x) · Eᵢ(x)` 可测。 -/
theorem measurable_fieldPairing (β k : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) :
    Measurable fun x : Fin 3 → ℝ =>
      ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i := by
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  exact Measurable.mul
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    (measurable_fieldFin β k i)

/-! ## 第五部分：换元后的逐点恒等式 -/

/-- **逐点恒等式**（换元 `x = T⁻¹ u` 之后）：核变成各向同性库仑核，
梯度按 `T⁻ᵀ = T⁻¹` 变换，两者恰好抵消为一个因子 `k`。 -/
theorem fieldPairing_Tinv (β k s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = 1 - β ^ 2)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) (u : Fin 3 → ℝ) :
    (∑ i : Fin 3, (fderiv ℝ φ (Tmap s⁻¹ u)) (Pi.single i 1) * fieldFin β k (Tmap s⁻¹ u) i)
      = k * ∑ i : Fin 3,
          (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
            (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hβ : 0 < 1 - β ^ 2 := by rw [← hs2]; exact pow_pos hs 2
  have hsqrt : Real.sqrt (1 - β ^ 2) = s := by rw [← hs2]; exact Real.sqrt_sq hs.le
  have hT : Tmap s (Tmap s⁻¹ u) = u := Tmap_inv_Tmap hs0 u
  have hfield : ∀ i : Fin 3, fieldFin β k (Tmap s⁻¹ u) i
      = k * (Tmap s⁻¹ u) i / (Real.sqrt (∑ j : Fin 3, u j ^ 2)) ^ 3 := by
    intro i
    rw [fieldFin_eq_sqrt_sum β k hβ (Tmap s⁻¹ u) i, hsqrt, hT]
  have hnorm : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (∑ j : Fin 3, u j ^ 2) :=
    norm_toLp_eq u
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hfield i, Tmap_apply, hnorm, fderiv_psiE_single φ s hφ u i]
  simp only [div_eq_mul_inv]
  ring

/-! ## 第六部分：主定理 -/

/-- **各向异性库仑场的弱散度**：
`∫ ∇φ · E = −(4πk/(1−β²)) φ(0)`，其中 `E = fieldFin β k`，`1 − β² > 0`。 -/
theorem grad_dot_field_integral (β k : ℝ) (hβ : 1 - β ^ 2 > 0)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    ∫ x, ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i
      = -(4 * Real.pi * k / (1 - β ^ 2)) * φ 0 := by
  set s : ℝ := Real.sqrt (1 - β ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - β ^ 2 := by
    rw [hsdef]; exact Real.sq_sqrt (le_of_lt hβ)
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 hβ
  have hs0 : s ≠ 0 := ne_of_gt hs
  set G : (Fin 3 → ℝ) → ℝ :=
    fun x => ∑ i : Fin 3, (fderiv ℝ φ x) (Pi.single i 1) * fieldFin β k x i with hGdef
  have hG : Measurable G := by
    rw [hGdef]; exact measurable_fieldPairing β k φ hφ
  have hG' : Measurable fun u : Fin 3 → ℝ => G (Tmap s⁻¹ u) :=
    hG.comp (LinearMap.continuous_of_finiteDimensional (Tmap s⁻¹)).measurable
  have hdet : LinearMap.det (Tmap s) ≠ 0 := by
    rw [Tmap_det]; exact pow_ne_zero 2 hs0
  have hcoef : |(LinearMap.det (Tmap s))⁻¹| = (s ^ 2)⁻¹ := by
    rw [Tmap_det]; exact abs_of_pos (inv_pos.2 (pow_pos hs 2))
  have hleft : ∫ x : Fin 3 → ℝ, G (Tmap s⁻¹ (Tmap s x)) = ∫ x : Fin 3 → ℝ, G x := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    show G (Tmap s⁻¹ (Tmap s x)) = G x
    rw [Tmap_inv_Tmap' hs0]
  have hcov : ∫ x : Fin 3 → ℝ, G x = (s ^ 2)⁻¹ * ∫ u : Fin 3 → ℝ, G (Tmap s⁻¹ u) := by
    have h := integral_comp_linearMap (Tmap s) hdet (fun u : Fin 3 → ℝ => G (Tmap s⁻¹ u)) hG'
    have h2 : ∫ x : Fin 3 → ℝ, G (Tmap s⁻¹ (Tmap s x))
        = |(LinearMap.det (Tmap s))⁻¹| * ∫ x : Fin 3 → ℝ, G (Tmap s⁻¹ x) := by
      simpa using h
    rw [hleft, hcoef] at h2
    exact h2
  have hpt : ∀ u : Fin 3 → ℝ, G (Tmap s⁻¹ u)
      = k * ∑ i : Fin 3,
          (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
            (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3) := by
    intro u
    simpa only [hGdef] using fieldPairing_Tinv β k s hs hs2 φ hφ u
  have hInt2 : ∫ u : Fin 3 → ℝ, G (Tmap s⁻¹ u)
      = k * ∫ u : Fin 3 → ℝ, (∑ i : Fin 3,
          (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
            (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3)) := by
    have hfun : (fun u : Fin 3 → ℝ => G (Tmap s⁻¹ u))
        = (fun u => k * ∑ i : Fin 3,
            (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
              (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3)) := funext hpt
    rw [hfun, integral_const_mul]
  have hEuclid : ∫ u : Fin 3 → ℝ, (∑ i : Fin 3,
      (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
        (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3))
      = -4 * Real.pi * φ 0 := by
    have hfun : (fun u : Fin 3 → ℝ => ∑ i : Fin 3,
        (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
          (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3))
        = fun u : Fin 3 → ℝ => (fun y : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3,
            (fderiv ℝ (psiE φ s) y) (EuclideanSpace.single i 1) *
              ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3)) (WithLp.toLp 2 u) := rfl
    rw [hfun, (EuclidTransport.integral_fin_to_euclid
      (fun y : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3,
        (fderiv ℝ (psiE φ s) y) (EuclideanSpace.single i 1) *
          ((y : Fin 3 → ℝ) i / ‖y‖ ^ 3))).symm,
      coulomb_laplacian_euclid (psiE φ s) (contDiff_psiE φ s hφ)
        (hasCompactSupport_psiE φ s hs0 hK)]
    rw [psiE_zero]
  have hmain : ∫ x : Fin 3 → ℝ, G x = -(4 * Real.pi * k / (1 - β ^ 2)) * φ 0 := by
    calc ∫ x : Fin 3 → ℝ, G x
        = (s ^ 2)⁻¹ * ∫ u : Fin 3 → ℝ, G (Tmap s⁻¹ u) := hcov
      _ = (s ^ 2)⁻¹ * (k * ∫ u : Fin 3 → ℝ, (∑ i : Fin 3,
            (fderiv ℝ (psiE φ s) (WithLp.toLp 2 u)) (EuclideanSpace.single i 1) *
              (u i / ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 3))) := by
          rw [hInt2]
      _ = (s ^ 2)⁻¹ * (k * (-4 * Real.pi * φ 0)) := by
          rw [hEuclid]
      _ = -(4 * Real.pi * k / (1 - β ^ 2)) * φ 0 := by
          rw [← hs2, div_eq_mul_inv]
          ring
  rw [hGdef] at hmain
  exact hmain

end

end ZhangUnifiedField
