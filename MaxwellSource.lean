import MaxwellSourceReduction
import Mathlib.Analysis.Distribution.Distribution

/-!
# 实例化 `MaxwellSourceReduction`：δ 源（点电荷）情形的安培–麦克斯韦

`MaxwellSourceReduction.ampere_from_gauss_for_translation` 是纯代数的：给定
`moduleDivergence E = ρ`，由平移关系构造出的磁场满足

`curl B = ⟨∂ₜE.x + β • ρ, ∂ₜE.y, ∂ₜE.z⟩`.

该项目已有两处实例化：

* `MaxwellVacuum.ampere_maxwell_off_charge`：电荷之外，`ρ = 0`，得到 `curl B = ∂ₜE`；
* 本文件：**点电荷 / δ 源**，`ρ = (q/ε) • δ₀`。

## 为什么分布 API 可直接使用

`Mathlib.Analysis.Distribution.Distribution` 中

`𝓓'^{n}(Ω, F) = Distribution Ω F n = 𝓓^{n}(Ω, ℝ) →L_c[ℝ] F`

就是“测试函数上的连续线性泛函”，它本质上是 `ContinuousLinearMap`，因此直接继承
`AddCommGroup` 与 `Module ℝ` 实例——正好是 `ampere_from_gauss_for_translation`
所要求的 `[AddCommGroup M] [Module K M]`（取 `K = ℝ`）。无需退回到手写的
“对偶对”模型。`δ₀` 即 `Distribution.delta 0`，其定义为 `f ↦ f 0`。

## 本文件做了什么

1. `Space`、`TestFun`、`Dist` 三个类型缩写：`ℝ³`、`𝓓(ℝ³)`、`𝓓'(ℝ³)`；
2. 分布空间的代数结构（`Dist_addCommGroup`、`Dist_module`）；
3. `deltaAt`（`δ₀`）与 `rhoDelta q ε = (q/ε) • δ₀`；
4. `DeltaSource q ε`：**把分布形式的高斯定律 `div E = (q/ε) δ₀` 作为字段假设**
   （主定理 `∫ ∇φ · E = −(q/ε) φ(0)` 由另一文件证明，此处只做代数实例化）；
5. `ampere_maxwell_delta_source`：δ 源情形的安培–麦克斯韦方程，
   *直接*调用 `ampere_from_gauss_for_translation`（证明只有一行）；
6. 若干推论：源项合并成 `(βq/ε) • δ₀`、只有 `x` 分量带源、
   在 `φ(0) = 0` 的测试函数上退化为无源形式（与 `MaxwellVacuum` 相容）；
7. `deltaSourceExample`：`DeltaSource q ε` 非空，故上述假设可满足。

本文件不含占位证明（placeholder proof）、不新增公理，也不修改任何已有文件。
-/

namespace ZhangUnifiedField

open MeasureTheory
open scoped Distributions

noncomputable section

/-! ## 1. 最小设置：空间、测试函数、分布 -/

/-- 物理空间 `ℝ³`。 -/
abbrev Space : Type := Fin 3 → ℝ

/-- `ℝ³` 上的测试函数空间 `𝓓(ℝ³)`（紧支撑 `C^∞` 函数，阶数不限）。 -/
abbrev TestFun : Type := 𝓓^{⊤}((⊤ : TopologicalSpace.Opens Space), ℝ)

/-- `ℝ³` 上的分布空间 `𝓓'(ℝ³)`：测试函数上的连续线性泛函。 -/
abbrev Dist : Type := 𝓓'((⊤ : TopologicalSpace.Opens Space), ℝ)

/-- `M := 𝓓'(ℝ³)` 是加法交换群（由 `ContinuousLinearMap` 继承）。 -/
@[instance_reducible]
def Dist_addCommGroup : AddCommGroup Dist := inferInstance

/-- `M := 𝓓'(ℝ³)` 是 `ℝ`-模（由 `ContinuousLinearMap` 继承）：
    纯代数引理要求的 `[AddCommGroup M] [Module K M]` 取 `K := ℝ` 即得到满足。 -/
@[instance_reducible]
def Dist_module : Module ℝ Dist := inferInstance

/-- 分布空间对测试函数的求值（即“配对”）是可加的。 -/
theorem Dist_apply_add (T S : Dist) (φ : TestFun) : (T + S) φ = T φ + S φ := by
  simp

/-- 分布空间对测试函数的求值是 `ℝ`-齐次的。 -/
theorem Dist_apply_smul (c : ℝ) (T : Dist) (φ : TestFun) : (c • T) φ = c * (T φ) := by
  simp

/-! ## 2. Dirac δ 与“电荷密度除以 ε” -/

/-- 原点处的 Dirac δ 分布 `δ₀ : φ ↦ φ(0)`。 -/
def deltaAt : Dist := Distribution.delta (0 : Space)

@[simp] theorem deltaAt_apply (φ : TestFun) : deltaAt φ = φ 0 :=
  Distribution.delta_apply 0 φ

/-- 高斯定律的右端：`ρ = (q/ε) • δ₀`（电荷密度除以介电常数）。 -/
def rhoDelta (q ε : ℝ) : Dist := (q / ε) • deltaAt

/-- `ρ` 在测试函数上的取值：`φ ↦ (q/ε) · φ(0)`。 -/
theorem rhoDelta_apply (q ε : ℝ) (φ : TestFun) : rhoDelta q ε φ = (q / ε) * φ 0 := by
  simp [rhoDelta]

/-- `δ` 源只“看见”测试函数在原点的值：若 `φ(0) = 0`，则源项为零。
    这正是本情形与 `MaxwellVacuum` 无源情形的接缝。 -/
theorem rhoDelta_apply_eq_zero (q ε : ℝ) (φ : TestFun) (hφ : φ 0 = 0) :
    rhoDelta q ε φ = 0 := by
  rw [rhoDelta_apply, hφ, mul_zero]

/-- 两个标量因子可以合并：`β • (q/ε) • δ₀ = (βq/ε) • δ₀`。 -/
theorem beta_smul_rhoDelta (β q ε : ℝ) :
    β • rhoDelta q ε = ((β * q) / ε) • deltaAt := by
  rw [rhoDelta, smul_smul, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]

/-! ## 3. 电场的导数矩阵与（作为假设的）分布形式高斯定律 -/

/-- δ 源情形下的电场导数矩阵：`E` 的第 `j` 列是电场的第 `j` 个空间方向导数
（取值于分布空间，因而允许点电荷这种奇异源）。

字段 `gauss` 就是分布形式的高斯定律 `div E = (q/ε) δ₀`；它在这里是**假设**，
其解析来源（`∫ ∇φ · E = −(q/ε) φ(0)`）由另一文件证明。 -/
structure DeltaSource (q ε : ℝ) where
  /-- 电场的方向导数矩阵，第 `j` 列沿 `eⱼ` 求导。 -/
  E : Vec3 (Vec3 Dist)
  /-- 分布形式的高斯定律。 -/
  gauss : moduleDivergence E = rhoDelta q ε

/-- 由平移关系构造的磁场（与 `MaxwellVacuum` 中的定义逐字相同）。 -/
def translationB (β : ℝ) (E : Vec3 (Vec3 Dist)) : Vec3 (Vec3 Dist) :=
  ⟨axisMagneticColumn β E.x, axisMagneticColumn β E.y, axisMagneticColumn β E.z⟩

/-- 平移关系给出 `∂ₜE = −β ∂ₓE`。 -/
def dtE (β : ℝ) (E : Vec3 (Vec3 Dist)) : Vec3 Dist :=
  ⟨-(β • E.x.x), -(β • E.x.y), -(β • E.x.z)⟩

/-- 假设并非空设：只在 `E.x.x` 上放 δ 源的矩阵满足 `div E = (q/ε) δ₀`。 -/
def deltaSourceExample (q ε : ℝ) : DeltaSource q ε where
  E := ⟨⟨rhoDelta q ε, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  gauss := by simp [moduleDivergence]

theorem deltaSource_nonempty (q ε : ℝ) : Nonempty (DeltaSource q ε) :=
  ⟨deltaSourceExample q ε⟩

/-! ## 4. 主结论：δ 源情形的安培–麦克斯韦方程 -/

/-- **点电荷（δ 源）的安培–麦克斯韦方程。**

设电场导数矩阵 `E` 在分布意义下满足高斯定律 `div E = (q/ε) δ₀`，
则由平移关系 `B = (−β∂ₓE_y, β∂ₓE_z; …)` 构造的磁场满足

`curl B = ⟨∂ₜE.x + β • ρ, ∂ₜE.y, ∂ₜE.z⟩`, 其中 `ρ = (q/ε) • δ₀`。

证明是对纯代数引理 `ampere_from_gauss_for_translation` 的直接套用：
`M := 𝓓'(ℝ³)`、`K := ℝ`。 -/
theorem ampere_maxwell_delta_source (β q ε : ℝ) (S : DeltaSource q ε) :
    moduleCurl (translationB β S.E) =
      ⟨(dtE β S.E).x + β • rhoDelta q ε, (dtE β S.E).y, (dtE β S.E).z⟩ :=
  ampere_from_gauss_for_translation β S.E (rhoDelta q ε) S.gauss

/-- 源项的定形：`curl B = ⟨∂ₜE.x + (βq/ε) • δ₀, ∂ₜE.y, ∂ₜE.z⟩`。 -/
theorem ampere_maxwell_delta_source' (β q ε : ℝ) (S : DeltaSource q ε) :
    moduleCurl (translationB β S.E) =
      ⟨(dtE β S.E).x + ((β * q) / ε) • deltaAt, (dtE β S.E).y, (dtE β S.E).z⟩ := by
  rw [ampere_maxwell_delta_source, beta_smul_rhoDelta]

/-- 只有 `x` 分量带源：另外两个分量是纯 `∂ₜE`。 -/
theorem curl_y_z_source_free (β q ε : ℝ) (S : DeltaSource q ε) :
    (moduleCurl (translationB β S.E)).y = (dtE β S.E).y ∧
      (moduleCurl (translationB β S.E)).z = (dtE β S.E).z := by
  rw [ampere_maxwell_delta_source]
  exact ⟨rfl, rfl⟩

/-- 在满足 `φ(0) = 0` 的测试函数上，δ 源不贡献；
    于是方程退化为无源（真空）形式，与 `MaxwellVacuum` 相容。 -/
theorem curl_source_free_test (β q ε : ℝ) (S : DeltaSource q ε)
    (φ : TestFun) (hφ : φ 0 = 0) :
    (moduleCurl (translationB β S.E)).x φ = (dtE β S.E).x φ := by
  rw [ampere_maxwell_delta_source]
  simp [rhoDelta_apply_eq_zero q ε φ hφ]

end

end ZhangUnifiedField
