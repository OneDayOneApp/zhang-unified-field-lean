import SolidAngleMeasure
import GravityCalculus
import FieldChecks

/-!
# 流线族：方向、权重与计数测度（P2-6）

§3.1–3.2 把引力归到"位移线"的计数上，但从未说明这些线作为一族对象是什么。
本文件把它显式化：一个**流线族**是有限个方向单元，每个单元带

* 方向 `direction i`（三维单位向量，仅作标记）；
* 立体角 `solidAngle i`（角测度）；
* 权重 `weight i`（单位立体角内的线数，即该单元的角密度）。

单元的计数是 `weight × solidAngle`，族的计数测度就是各单元计数之和。
在此之上检查三件事：

1. **均匀权重 ⇒ 均匀角密度 ⇒ §3.2 的公式**：`mass_of_uniform_family` 证明，
   若所有单元权重相同，则族的质量恰为 `k·ρ`，与单元个数、角度分布无关。
2. **引力公式**：`induced_flux_from_count` 证明，族诱导场的球面通量恰为
   `-fullAngle · G · k · 总计数`——只依赖总计数，不依赖计数如何在单元间分布。
3. **方向是惰性的**：`familyMass_independent_of_directions` 证明，改变方向标记
   不改变族的质量与场。因此"指定方向"对结果没有约束力。
4. **非均匀权重没有共同密度**：`no_common_density_of_unequal_weights` 用
   `common_density_iff` 的机制证明，两单元角相等而权重不同时，整族不存在共同角密度。

结论：流线族可以显式建立，均匀情形确实导出 §3.2 的质量与引力公式；
但方向数据不进入任何结果，而均匀性是一条必须假定、无法由族结构推出的条件。
-/

namespace ZhangUnifiedField

/-- 流线族：`n` 个方向单元。`direction` 是标记，`solidAngle` 是角测度，
    `weight` 是单位立体角内的线数（角密度）。 -/
structure LineFamily (n : ℕ) where
  direction : Fin n → Vec3 ℝ
  solidAngle : Fin n → ℝ
  weight : Fin n → ℝ

variable {n : ℕ}

/-- 单元计数 = 权重 × 立体角。 -/
def cellCount (f : LineFamily n) (i : Fin n) : ℝ := f.weight i * f.solidAngle i

/-- 族的总计数（计数测度的总质量）。 -/
noncomputable def totalCount (f : LineFamily n) : ℝ :=
  Finset.univ.sum (fun i => cellCount f i)

/-- 族的总角测度。 -/
noncomputable def totalAngle (f : LineFamily n) : ℝ :=
  Finset.univ.sum (fun i => f.solidAngle i)

/-- 由族诱导的质量：§3.2 的 `几何质量 = 耦合 × 总计数 / 总角测度`。 -/
noncomputable def familyMass (k : ℝ) (f : LineFamily n) : ℝ :=
  geometricMass k (totalCount f) (totalAngle f)

/-- 均匀权重使族的质量只由权重与耦合决定：
    与单元个数、角度如何分布都无关。这就是 §3.2 的公式。 -/
theorem mass_of_uniform_family (k ρ : ℝ) (f : LineFamily n)
    (hunif : ∀ i, f.weight i = ρ) (hΩ : totalAngle f ≠ 0) :
    familyMass k f = k * ρ := by
  have hcount : totalCount f = ρ * totalAngle f := by
    simp only [totalCount, cellCount, totalAngle]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hunif i])
  simp only [familyMass, hcount, geometricMass]
  field_simp [hΩ]

/-- 两单元角相等而权重不同时，整族不存在共同角密度。
    这正是 §3.2 的充要条件在族上的表现。 -/
theorem no_common_density_of_unequal_weights (f : LineFamily n) {i j : Fin n}
    (hΩ : f.solidAngle i = f.solidAngle j) (hΩ0 : f.solidAngle i ≠ 0)
    (hw : f.weight i ≠ f.weight j) :
    ¬ ∃ ρ : ℝ,
      cellCount f i = ρ * f.solidAngle i ∧ cellCount f j = ρ * f.solidAngle j := by
  rintro ⟨ρ, h₁, h₂⟩
  simp only [cellCount] at h₁ h₂
  have h₂' : f.weight j * f.solidAngle i = ρ * f.solidAngle i := by
    rw [hΩ]
    exact h₂
  exact hw (mul_right_cancel₀ hΩ0 (by rw [h₁, h₂']))

/-- 方向数据不进入结果：改变方向标记不改变质量。 -/
theorem familyMass_independent_of_directions (k : ℝ) (f g : LineFamily n)
    (hw : ∀ i, g.weight i = f.weight i) (ha : ∀ i, g.solidAngle i = f.solidAngle i) :
    familyMass k g = familyMass k f := by
  have hc : totalCount g = totalCount f := by
    simp only [totalCount, cellCount]
    exact Finset.sum_congr rfl (fun i _ => by rw [hw i, ha i])
  have hΩ : totalAngle g = totalAngle f := by
    simp only [totalAngle]
    exact Finset.sum_congr rfl (fun i _ => ha i)
  rw [familyMass, familyMass, hc, hΩ]

/-- 族诱导的场：径向反平方，强度由族质量决定。 -/
noncomputable def inducedField (G k : ℝ) (f : LineFamily n) (r : ℝ) (x : Vec3 ℝ) : Vec3 ℝ :=
  gravity G (familyMass k f) r x

/-- 诱导场是纯径向的，径向分量与 `gravity` 一致。 -/
theorem inducedField_radial {G k : ℝ} {f : LineFamily n} {r : ℝ} {x : Vec3 ℝ}
    (hr : r ≠ 0) (hx : normSq x = r ^ 2) :
    dot (inducedField G k f r x) (scale (1 / r) x) = -(G * familyMass k f) / r ^ 2 :=
  gravity_radial G (familyMass k f) r x hr hx

/-- 引力公式：球面通量只依赖**总计数**，不依赖计数如何在单元间分布，
    也不依赖方向标记。 -/
theorem induced_flux_from_count (G k : ℝ) (f : LineFamily n) (r : ℝ) (x : Vec3 ℝ)
    (hr : r ≠ 0) (hΩ : totalAngle f ≠ 0) (hx : normSq x = r ^ 2) :
    (totalAngle f * r ^ 2) * dot (inducedField G k f r x) (scale (1 / r) x) =
      -(G * k * totalCount f) :=
  gravity_flux_from_count G k (totalCount f) r (totalAngle f) x hr hΩ hx

open MeasureTheory

/-- 同一结论的积分形式：族诱导场的球面通量等于 `-fullAngle · G · 族质量`。 -/
theorem inducedField_flux {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (G k : ℝ) (f : LineFamily n)
    (r fullAngle : ℝ) (hr : r ≠ 0)
    (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (inducedField G k f r (u p)) (scale (1 / r) (u p)) ∂μ) =
      -(fullAngle * G * familyMass k f) :=
  gravity_sphere_integral μ u G (familyMass k f) r fullAngle hr sphere area

end ZhangUnifiedField
