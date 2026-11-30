import CommonSourceLaw

/-!
# 扇区化共同源：让质量与电荷独立，同时保住通量核

`CommonSourceLaw` 证明了一个**标量**计数会把两个扇区锁在一起：
共用一个计数与角测度时，电荷质量比只由耦合之比决定。本文件给出最小的修正，
即两条**带符号**的位移线计数：

* 质量取两条计数之和，乘引力耦合；
* 电荷取两条计数之差，乘电磁耦合。

于是两者可以独立取值，而几何核完全不变。文件证明：

* `realizes_any_pair`：任意一对 `(m, q)` 都能由某组计数实现；
* `realizes_any_ratio`：任意电荷质量比都能实现；
* `counts_roundtrip`：由 `(m, q)` 反解出的计数恰好还原原来的计数，
  所以扇区化需要两参数，且两个就够；
* `scalar_cannot_separate`：标量源做不到这一点，两条计数是必要的；
* `signed_source_flux`：两条通量定律在扇区化之后照旧成立。
-/

namespace ZhangUnifiedField

/-- 带符号计数：两条位移线族、一个角测度、两个扇区耦合常数。 -/
structure SignedSource (K : Type) where
  positive : K
  negative : K
  solidAngle : K
  gravityCoupling : K
  electricCoupling : K

namespace SignedSource

variable {K : Type} [Lean.Grind.Field K]

/-- 质量 = 引力耦合 × (count₊ + count₋) / 角测度。 -/
def mass (s : SignedSource K) : K :=
  s.gravityCoupling * (s.positive + s.negative) / s.solidAngle

/-- 电荷 = 电磁耦合 × (count₊ - count₋) / 角测度。 -/
def charge (s : SignedSource K) : K :=
  s.electricCoupling * (s.positive - s.negative) / s.solidAngle

/-- 由目标质量和电荷反解计数。这里 `2` 可逆是必需条件（特征 ≠ 2）。 -/
def ofMassCharge (m q kg kq Ω : K) : SignedSource K :=
  ⟨(m / kg + q / kq) * Ω / 2, (m / kg - q / kq) * Ω / 2, Ω, kg, kq⟩

/-- 反解出的源确实给出目标质量。 -/
theorem mass_ofMassCharge (m q kg kq Ω : K)
    (hkg : kg ≠ 0) (hΩ : Ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    mass (ofMassCharge m q kg kq Ω) = m := by
  simp only [mass, ofMassCharge]
  grind

/-- 反解出的源确实给出目标电荷。 -/
theorem charge_ofMassCharge (m q kg kq Ω : K)
    (hkq : kq ≠ 0) (hΩ : Ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    charge (ofMassCharge m q kg kq Ω) = q := by
  simp only [charge, ofMassCharge]
  grind

/-- 任意一对目标量都能实现：两扇区在扇区化之后真正独立。 -/
theorem realizes_any_pair (m q kg kq Ω : K)
    (hkg : kg ≠ 0) (hkq : kq ≠ 0) (hΩ : Ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ s : SignedSource K, mass s = m ∧ charge s = q :=
  ⟨ofMassCharge m q kg kq Ω,
    mass_ofMassCharge m q kg kq Ω hkg hΩ h2,
    charge_ofMassCharge m q kg kq Ω hkq hΩ h2⟩

/-- 任意电荷质量比都能实现，不需要额外约束。 -/
theorem realizes_any_ratio (m t kg kq Ω : K)
    (hkg : kg ≠ 0) (hkq : kq ≠ 0) (hΩ : Ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ s : SignedSource K, mass s = m ∧ charge s = t * mass s := by
  obtain ⟨s, hmass, hcharge⟩ := realizes_any_pair m (t * m) kg kq Ω hkg hkq hΩ h2
  refine ⟨s, hmass, ?_⟩
  rw [hcharge, hmass]

/-- 扇区化的代价：同一个质量可以配任意不同的电荷。这个共同源对 `(m, q)`
    不施加任何约束——它只提供结构，不提供预言。 -/
theorem no_ratio_constraint (m kg kq Ω : K)
    (hkg : kg ≠ 0) (hkq : kq ≠ 0) (hΩ : Ω ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ s t : SignedSource K, mass s = m ∧ mass t = m ∧ charge s ≠ charge t := by
  obtain ⟨s, hs, hsc⟩ := realizes_any_pair m 0 kg kq Ω hkg hkq hΩ h2
  obtain ⟨t, ht, htc⟩ := realizes_any_pair m 1 kg kq Ω hkg hkq hΩ h2
  refine ⟨s, t, hs, ht, ?_⟩
  rw [hsc, htc]
  grind

/-- 反向唯一性：由 `(m, q)` 还原出的计数就是原来的计数。
    所以扇区化恰好需要两个参数，不多不少。 -/
theorem counts_roundtrip (s : SignedSource K)
    (_hkg : s.gravityCoupling ≠ 0) (_hkq : s.electricCoupling ≠ 0)
    (hΩ : s.solidAngle ≠ 0) (h2 : (2 : K) ≠ 0) :
    (ofMassCharge (mass s) (charge s) s.gravityCoupling s.electricCoupling s.solidAngle).positive
        = s.positive ∧
      (ofMassCharge (mass s) (charge s) s.gravityCoupling s.electricCoupling s.solidAngle).negative
        = s.negative := by
  simp only [ofMassCharge, mass, charge]
  constructor <;> grind

/-- 标量源无法把零电荷与正质量分开：这就是必须用两条带符号计数的原因。 -/
theorem scalar_cannot_separate (Ω kg kq m : K)
    (hm : m ≠ 0) (hkq : kq ≠ 0) (hΩ : Ω ≠ 0) :
    ¬ ∃ c : K,
      CountedSource.strength (⟨c, Ω, kg⟩ : CountedSource K) = m ∧
        CountedSource.strength (⟨c, Ω, kq⟩ : CountedSource K) = 0 := by
  rintro ⟨c, hmass, hcharge⟩
  simp only [CountedSource.strength] at hmass hcharge
  grind

end SignedSource

section Flux

open MeasureTheory

/-- 扇区化不改变几何核：质量与电荷独立取值，两条通量定律同时成立。 -/
theorem signed_source_flux {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (s : SignedSource ℝ) (G ε r : ℝ)
    (hr : r ≠ 0) (hε : ε ≠ 0) (hΩ : s.solidAngle ≠ 0)
    (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = s.solidAngle * r ^ 2) :
    (∫ p, dot (gravity G s.mass r (u p)) (scale (1 / r) (u p)) ∂μ) =
        -(s.solidAngle * G * s.mass) ∧
      (∫ p, dot (coulombField s.charge s.solidAngle ε r (u p)) (scale (1 / r) (u p)) ∂μ) =
        s.charge / ε :=
  ⟨gravity_flux_common_kernel μ u G s.mass r s.solidAngle hr sphere area,
    coulomb_flux_common_kernel μ u s.charge ε s.solidAngle r hr hε hΩ sphere area⟩

end Flux

end ZhangUnifiedField
