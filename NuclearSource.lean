import NuclearCoupling
import CommonSourceLaw

/-!
# 核力扇区的正面构造（P2-13）

P1-5 已经证明：第 9 章候选场在任何标量耦合下都只能给出**切向、∝速度**的力，
不可能是核力。本文件换一条路，直接构造一个**独立**的核力源，并逐条检验
核力的四个观测特征：

1. **径向**：场平行于位置矢量（叉积为零）；
2. **吸引**：径向分量为负（力指向源）；且径向分量恰为
   `yukawaRadialForce`，与 P2 的对照模型完全一致；
3. **静态**：场只依赖位置，不依赖试探体的速度；
4. **短程**：源强度带屏蔽因子 `exp(-μr)`，每前进一个单位距离，
   强度至多乘 `2·exp(-μ)`——指数衰减，没有 1/r² 尾巴。

代价也写清楚了：屏蔽因子 `exp(-μr)` 是一条**独立边界条件**，它不能从
§3.2 的均匀角密度推出（均匀角密度给出的是不随半径变化的通量）。
同时给出反面定理：第 9 章候选场依赖速度，因此它不可能是这里的静态场。
-/

namespace ZhangUnifiedField

/-- 屏蔽因子：核力源的边界条件，每条位移线的权重随距离指数衰减。 -/
noncomputable def screening (μ r : ℝ) : ℝ :=
  Real.exp (-(μ * r))

/-- 屏蔽后的完整耦合：`coupling × exp(-μr) × (1 + μr)`。 -/
noncomputable def screenedCoupling (coupling μ r : ℝ) : ℝ :=
  coupling * screening μ r * (1 + μ * r)

/-- 独立核力源的场：`-(screenedCoupling)/r³ · x`。
    径向分量为 `-screenedCoupling/r²`，正好是 `yukawaRadialForce`。 -/
noncomputable def nuclearField (coupling μ r : ℝ) (x : Vec3 ℝ) : Vec3 ℝ :=
  scale (-(screenedCoupling coupling μ r) / r ^ 3) x

/-- 特征 1：场是纯径向的，与位置矢量平行。 -/
theorem nuclearField_radial (coupling μ r : ℝ) (x : Vec3 ℝ) :
    cross (nuclearField coupling μ r x) x = ⟨0, 0, 0⟩ := by
  simp only [nuclearField, scale, cross]
  congr 1 <;> ring

/-- 特征 1'：径向分量等于对照模型 `yukawaRadialForce`，两者逐点一致。 -/
theorem nuclearField_radial_eq_yukawa (coupling μ r : ℝ) {x : Vec3 ℝ}
    (hr : r ≠ 0) (hx : normSq x = r ^ 2) :
    dot (nuclearField coupling μ r x) (scale (1 / r) x) =
      yukawaRadialForce coupling μ r := by
  have key : dot (nuclearField coupling μ r x) (scale (1 / r) x) =
      (-(screenedCoupling coupling μ r) / r ^ 3) * (1 / r) * normSq x := by
    simp only [nuclearField, scale, dot, normSq]
    ring
  rw [key, hx]
  simp only [screenedCoupling, screening, yukawaRadialForce]
  field_simp [hr]

/-- 对照模型的径向力为负（吸引）。 -/
theorem yukawaRadialForce_neg {coupling μ r : ℝ}
    (hc : 0 < coupling) (hμ : 0 ≤ μ) (hr : 0 < r) :
    yukawaRadialForce coupling μ r < 0 := by
  have hfac : 0 < 1 + μ * r := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ hr.le)
  have hnum : 0 < coupling * Real.exp (-(μ * r)) * (1 + μ * r) :=
    mul_pos (mul_pos hc (Real.exp_pos _)) hfac
  simp only [yukawaRadialForce]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (pow_pos hr 2)

/-- 特征 2：场是吸引的：径向分量严格为负。 -/
theorem nuclearField_attractive (coupling μ r : ℝ) {x : Vec3 ℝ}
    (hc : 0 < coupling) (hμ : 0 ≤ μ) (hr : 0 < r) (hx : normSq x = r ^ 2) :
    dot (nuclearField coupling μ r x) (scale (1 / r) x) < 0 := by
  rw [nuclearField_radial_eq_yukawa coupling μ r hr.ne' hx]
  exact yukawaRadialForce_neg hc hμ hr

/-- 特征 4：源强度按单位距离几何衰减，每前进 1 至多乘 `2·exp(-μ)`。 -/
theorem screenedCoupling_decay (coupling μ r : ℝ)
    (hc : 0 ≤ coupling) (hμ : 0 < μ) (hr : 1 ≤ r) :
    screenedCoupling coupling μ (r + 1) ≤
      2 * Real.exp (-μ) * screenedCoupling coupling μ r := by
  have hexp : Real.exp (-(μ * (r + 1))) = Real.exp (-(μ * r)) * Real.exp (-μ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : 1 + μ * (r + 1) ≤ 2 * (1 + μ * r) := by nlinarith
  have h1 : 0 < Real.exp (-(μ * r)) := Real.exp_pos _
  have h2 : 0 < Real.exp (-μ) := Real.exp_pos _
  simp only [screenedCoupling, screening, hexp]
  have hnonneg : 0 ≤ coupling * Real.exp (-(μ * r)) * Real.exp (-μ) :=
    mul_nonneg (mul_nonneg hc h1.le) h2.le
  have hstep := mul_le_mul_of_nonneg_left hfac hnonneg
  nlinarith [hstep]

/-- 特征 3（对照）：第 9 章候选场依赖试探体的速度，所以不是静态场：
    同一位置、两个不同速度给出不同的场。 -/
theorem ansatz_depends_on_velocity (G m r : ℝ) (x dx₁ dx₂ : Vec3 ℝ)
    (hGm : G * m ≠ 0) (hr : r ≠ 0) (hne : dx₁ ≠ dx₂) :
    gravityTrajectoryRate G m r 0 x dx₁ ≠ gravityTrajectoryRate G m r 0 x dx₂ := by
  have key (dx : Vec3 ℝ) :
      gravityTrajectoryRate G m r 0 x dx = scale (-(G * m) / r ^ 3) dx := by
    simp only [gravityTrajectoryRate, sub, scale]
    congr 1 <;> ring
  have ha : -(G * m) / r ^ 3 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hGm) (pow_ne_zero 3 hr)
  have hinj : ∀ {u v : Vec3 ℝ}, scale (-(G * m) / r ^ 3) u = scale (-(G * m) / r ^ 3) v → u = v := by
    intro u v h
    rcases u with ⟨ux, uy, uz⟩
    rcases v with ⟨vx, vy, vz⟩
    simp only [scale, Vec3.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ ha h.1, mul_left_cancel₀ ha h.2.1, mul_left_cancel₀ ha h.2.2⟩
  rw [key, key]
  exact fun h => hne (hinj h)

open MeasureTheory

/-- 通量用同一个几何核：球面通量等于 `fullAngle × (-screenedCoupling)`，
    只是 κ 从常数换成了随半径变化的屏蔽值。 -/
theorem nuclearField_flux {S : Type*} [MeasurableSpace S]
    (μS : Measure S) (u : S → Vec3 ℝ) (coupling μ r fullAngle : ℝ)
    (hr : r ≠ 0) (sphere : ∀ p, normSq (u p) = r ^ 2)
    (area : μS.real Set.univ = fullAngle * r ^ 2) :
    (∫ p, dot (nuclearField coupling μ r (u p)) (scale (1 / r) (u p)) ∂μS) =
      fullAngle * (-(screenedCoupling coupling μ r)) :=
  inverse_square_flux μS u (-(screenedCoupling coupling μ r)) r fullAngle hr sphere area

end ZhangUnifiedField
