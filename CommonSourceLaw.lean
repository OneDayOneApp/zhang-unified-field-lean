import FieldChecks
import SolidAngleMeasure

/-!
# 共同源：代数形式与共同的几何核

§3.1–3.2 用位移线计数除以角测度定义质量，§10.1 用"电荷除以全立体角"
定义库仑场。本文件按 P3-4 的要求，把这两处共有的结构抽成一个 Lean 对象，
再分别证明：

* **共同的部分**。源强度写成 `耦合 × 计数 / 角测度`，§3.2 的几何质量是它的
  实例；一条反平方通量引理同时给出引力通量 `-fullAngle·G·m` 和库仑通量
  `q/ε`，两个扇区共用一个证明。
* **不能共同的部分**。若两个扇区共用同一个标量计数与角测度，则电荷质量比
  只由耦合之比决定，与计数和角测度都无关。因此标量计数无法同时容纳
  独立的质量与电荷：共同源必须按扇区分辨，而这恰好是
  `no_electric_predictor_from_momentum_data` 所要求的额外输入。
-/

namespace ZhangUnifiedField

/-- 计数型源：总计数、角测度、以及该扇区的耦合常数。
    `CountedSource.strength` 是它给出的源强度（质量或电荷）。 -/
structure CountedSource (K : Type) where
  count : K
  solidAngle : K
  coupling : K

namespace CountedSource

variable {K : Type} [Lean.Grind.Field K]

/-- 源强度 = 耦合 × 计数 / 角测度。 -/
def strength (s : CountedSource K) : K := s.coupling * s.count / s.solidAngle

/-- §3.2 的几何质量正是计数型源的强度，形状完全一致。 -/
theorem geometricMass_eq_strength (k count solidAngle : K) :
    geometricMass k count solidAngle =
      strength (⟨count, solidAngle, k⟩ : CountedSource K) := rfl

/-- 共用同一个标量计数与角测度时，两扇区强度之比只由耦合之比决定。 -/
theorem strength_div_eq_coupling_div (c Ω k₁ k₂ : K)
    (hc : c ≠ 0) (hΩ : Ω ≠ 0) (hk₂ : k₂ ≠ 0) :
    strength (⟨c, Ω, k₁⟩ : CountedSource K) / strength (⟨c, Ω, k₂⟩ : CountedSource K) =
      k₁ / k₂ := by
  simp only [strength]
  grind

/-- 由此：标量共同计数下，任意两个物体的电荷质量比相同，
    即使它们的计数完全不同。 -/
theorem charge_mass_ratio_universal (c₁ c₂ Ω kq kg : K)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (hΩ : Ω ≠ 0) (hg : kg ≠ 0) :
    strength (⟨c₁, Ω, kq⟩ : CountedSource K) / strength (⟨c₁, Ω, kg⟩ : CountedSource K) =
      strength (⟨c₂, Ω, kq⟩ : CountedSource K) / strength (⟨c₂, Ω, kg⟩ : CountedSource K) := by
  rw [strength_div_eq_coupling_div c₁ Ω kq kg h₁ hΩ hg,
    strength_div_eq_coupling_div c₂ Ω kq kg h₂ hΩ hg]

/-- 反之，若两个物体的电荷质量比不同，则它们不可能共用同一组耦合常数：
    共同源至少要多出一个按扇区区分的自由度。 -/
theorem ratio_variation_needs_sector_data {c₁ c₂ Ω kq kg : K}
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (hΩ : Ω ≠ 0) (hg : kg ≠ 0)
    (h : strength (⟨c₁, Ω, kq⟩ : CountedSource K) / strength (⟨c₁, Ω, kg⟩ : CountedSource K) ≠
      strength (⟨c₂, Ω, kq⟩ : CountedSource K) / strength (⟨c₂, Ω, kg⟩ : CountedSource K)) :
    False :=
  h (charge_mass_ratio_universal c₁ c₂ Ω kq kg h₁ h₂ hΩ hg)

end CountedSource

section Flux

open MeasureTheory

/-- 共同的几何核：径向反平方场 `κ x / r³` 在参考球模型下的通量。
    引力和库仑都只是这一个引理的不同 κ。 -/
theorem inverse_square_flux {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (κ r fullAngle : ℝ)
    (hr : r ≠ 0) (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (scale (κ / r ^ 3) (u p)) (scale (1 / r) (u p)) ∂μ) = fullAngle * κ := by
  have key (p : S) :
      dot (scale (κ / r ^ 3) (u p)) (scale (1 / r) (u p)) =
        (κ / r ^ 3) * (1 / r) * normSq (u p) := by
    simp only [dot, scale, normSq]
    ring
  have radial : (fun p => dot (scale (κ / r ^ 3) (u p)) (scale (1 / r) (u p))) =ᵐ[μ]
      (fun _ => κ / r ^ 2) := by
    refine Filter.Eventually.of_forall (fun p => ?_)
    change dot (scale (κ / r ^ 3) (u p)) (scale (1 / r) (u p)) = κ / r ^ 2
    rw [key p, sphere p]
    field_simp [hr]
  rw [integral_congr_ae radial, integral_const, smul_eq_mul, area]
  field_simp [hr]

/-- 引力通量：共同核取 `κ = -G·m`。与库仑共用同一个证明。 -/
theorem gravity_flux_common_kernel {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (G m r fullAngle : ℝ)
    (hr : r ≠ 0) (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μ.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (gravity G m r (u p)) (scale (1 / r) (u p)) ∂μ) = -(fullAngle * G * m) := by
  have h := inverse_square_flux μ u (-(G * m)) r fullAngle hr sphere area
  have hfun : (fun p => dot (gravity G m r (u p)) (scale (1 / r) (u p))) =
      (fun p => dot (scale (-(G * m) / r ^ 3) (u p)) (scale (1 / r) (u p))) := by
    funext p
    rfl
  rw [hfun, h]
  ring

/-- 库仑通量：同一个引理，共同核取 `κ = q / (fullAngle·ε)`。 -/
theorem coulomb_flux_common_kernel {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (u : S → Vec3 ℝ) (q ε fullAngle r : ℝ)
    (hr : r ≠ 0) (hε : ε ≠ 0) (hΩ : fullAngle ≠ 0)
    (sphere : ∀ p, normSq (u p) = r ^ 2) (area : μ.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (coulombField q fullAngle ε r (u p)) (scale (1 / r) (u p)) ∂μ) = q / ε := by
  have hfun : (fun p => dot (coulombField q fullAngle ε r (u p)) (scale (1 / r) (u p))) =
      (fun p => dot (scale ((q / (fullAngle * ε)) / r ^ 3) (u p))
        (scale (1 / r) (u p))) := by
    funext p
    simp only [coulombField, dot, scale]
    field_simp [hr, hε, hΩ]
  rw [hfun, inverse_square_flux μ u (q / (fullAngle * ε)) r fullAngle hr sphere area]
  field_simp [hΩ, hε]

end Flux

end ZhangUnifiedField
