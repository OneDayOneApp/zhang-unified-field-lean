import NuclearSource
import SectorSource

/-!
# 三个扇区的合流（P3-4）

前面几轮把共同源一路做到核力：`CommonSourceLaw` 给出“源强度 = 耦合 × 计数 / 角测度”，
`SectorSource` 用两条带符号计数让质量与电荷独立，`NuclearSource` 用屏蔽因子给出
径向、吸引、静态、短程的核力场。

本文件把它们写成**同一个代数形式**：

    源强度 = 耦合 × 角密度

三个扇区只在两处不同：

| 扇区 | 角密度 | 耦合 |
| --- | --- | --- |
| 引力 | `count / Ω`（§3.2 的均匀密度） | `G` |
| 电磁 | `(count₊ + count₋) / Ω` 或 `(count₊ - count₋) / Ω` | 对应耦合 |
| 核力 | `ρ · e^{-μr} · (1 + μr)`（屏蔽密度） | `g` |

于是“统一”的最终形态是明确的：**一套源强度代数，三条密度律**。前两条是常密度，
通量与半径无关；第三条随半径指数衰减。当 `μ = 0` 时第三条退回常密度，
三个扇区在代数上完全重合。
-/

namespace ZhangUnifiedField

/-- 统一的源强度代数：强度 = 耦合 × 角密度。 -/
def sectorStrength (coupling density : ℝ) : ℝ := coupling * density

/-- 角密度：单位立体角内的位移线数。 -/
noncomputable def angularDensity (count solidAngle : ℝ) : ℝ := count / solidAngle

/-- 引力扇区：§3.2 的几何质量强度就是 `耦合 × 角密度`。 -/
theorem gravity_is_sectorStrength (count solidAngle coupling : ℝ) :
    CountedSource.strength (⟨count, solidAngle, coupling⟩ : CountedSource ℝ) =
      sectorStrength coupling (angularDensity count solidAngle) := by
  simp only [CountedSource.strength, sectorStrength, angularDensity]
  exact mul_div_assoc coupling count solidAngle

/-- 均匀角密度使强度与半径无关：这正是 §3.2 的前提，也是通量不随半径变化的原因。 -/
theorem uniform_density_strength (count solidAngle ρ coupling : ℝ)
    (hΩ : solidAngle ≠ 0) (hcount : count = ρ * solidAngle) :
    CountedSource.strength (⟨count, solidAngle, coupling⟩ : CountedSource ℝ) =
      sectorStrength coupling ρ := by
  subst hcount
  simp only [CountedSource.strength, sectorStrength]
  field_simp [hΩ]

/-- 电磁扇区：带符号计数的质量强度是 `耦合 × 计数密度`。 -/
theorem mass_is_sectorStrength (s : SignedSource ℝ) (hΩ : s.solidAngle ≠ 0) :
    SignedSource.mass s =
      sectorStrength s.gravityCoupling
        (angularDensity (s.positive + s.negative) s.solidAngle) := by
  simp only [SignedSource.mass, sectorStrength, angularDensity]
  field_simp [hΩ]

/-- 带符号计数的电荷强度同样是 `耦合 × 计数密度`。 -/
theorem charge_is_sectorStrength (s : SignedSource ℝ) (hΩ : s.solidAngle ≠ 0) :
    SignedSource.charge s =
      sectorStrength s.electricCoupling
        (angularDensity (s.positive - s.negative) s.solidAngle) := by
  simp only [SignedSource.charge, sectorStrength, angularDensity]
  field_simp [hΩ]

/-- 屏蔽密度：核力扇区的角密度，随半径指数衰减。 -/
noncomputable def screenedDensity (ρ μ r : ℝ) : ℝ :=
  ρ * (Real.exp (-(μ * r)) * (1 + μ * r))

/-- 核力扇区的源强度：`耦合 × 屏蔽密度`，与 `screenedCoupling` 一致。 -/
noncomputable def nuclearStrength (coupling ρ μ r : ℝ) : ℝ :=
  sectorStrength coupling (screenedDensity ρ μ r)

theorem nuclearStrength_eq_screenedCoupling (coupling μ r : ℝ) :
    nuclearStrength coupling 1 μ r = screenedCoupling coupling μ r := by
  simp only [nuclearStrength, sectorStrength, screenedDensity, screenedCoupling, screening]
  ring

/-- `μ = 0` 时屏蔽密度退回常密度：三个扇区在代数上重合。 -/
theorem screenedDensity_zero (ρ r : ℝ) : screenedDensity ρ 0 r = ρ := by
  simp [screenedDensity]

/-- 核力扇区因此也在同一个代数下：强度 = 耦合 × 角密度。 -/
theorem nuclear_is_sectorStrength (coupling ρ μ r : ℝ) :
    nuclearStrength coupling ρ μ r = sectorStrength coupling (screenedDensity ρ μ r) := rfl

open MeasureTheory

/-- 通量仍出自同一个几何核，只是 κ 换成屏蔽密度：
    球面通量 = `fullAngle × (-强度)`。 -/
theorem nuclearStrength_flux {S : Type*} [MeasurableSpace S]
    (μS : Measure S) (u : S → Vec3 ℝ) (g μ r fullAngle : ℝ)
    (hr : r ≠ 0) (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μS.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (nuclearField g μ r (u p)) (scale (1 / r) (u p)) ∂μS) =
      fullAngle * (-(nuclearStrength g 1 μ r)) := by
  rw [nuclearField_flux μS u g μ r fullAngle hr sphere area,
    nuclearStrength_eq_screenedCoupling]

end ZhangUnifiedField
