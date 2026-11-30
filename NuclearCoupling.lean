import FieldChecks
import NuclearComparison

/-!
# 核力扇区的耦合律（P1-5）

§5.2 把一个核力候选项写成 `m·Ċ`，第 9 章把"引力场沿轨迹的变化率"当成核力场。
两处之间缺一条耦合律：第 9 章的场单位是 m/s³，`m·Ċ` 的单位是 N，需要一个
量纲转换系数。本文件给出最小的标量耦合律 `F = m·c·D`（`c` 为转换系数），
再把它与 §5.2 的候选项接上，并**推出它的全部后果**：

* 静止轨迹上力为零；
* 定半径运动中力与速度成正比、且与径向正交（纯切向）；
* 因此标量耦合不可能把第 9 章的场变成径向力——径向吸引力需要非标量耦合。

结论是负面的，但它是明确的：这条耦合律不是"还没写"，而是写了之后与
"第 9 章场应当是径向核力"的读法不相容。
-/

namespace ZhangUnifiedField

/-- 核力扇区的标量耦合律：`F = m · c · D`。
    `c` 把第 9 章场（m/s³）折算成加速度（m/s³ × s = m/s² 需 c 含时间量纲）。 -/
noncomputable def nuclearForce (m c : ℝ) (D : Vec3 ℝ) : Vec3 ℝ :=
  scale (m * c) D

/-- 耦合律与 §5.2 的核力候选项完全一致：把质量变化率取成 `c · D`。 -/
theorem nuclearForce_eq_momentumCandidate (m dm c : ℝ) (C v dv D : Vec3 ℝ) :
    (momentumTerms m dm C v (scale c D) dv).nuclearCandidate = nuclearForce m c D := by
  simp only [momentumTerms, nuclearForce, scale]
  congr 1 <;> ring

/-- 零向量判断的辅助：非零向量的 `normSq` 非零。 -/
theorem normSq_ne_zero_of_ne_zero {x : Vec3 ℝ} (hx : x ≠ ⟨0, 0, 0⟩) :
    normSq x ≠ 0 := by
  rcases x with ⟨a, b, c⟩
  intro h
  simp only [normSq, dot] at h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact hx (by rw [ha, hb, hc])

/-- 定半径运动中，第 9 章候选场与径向正交：它只剩切向分量。 -/
theorem gravityRate_dot_radius (G m r : ℝ) (x dx : Vec3 ℝ) (horth : dot x dx = 0) :
    dot (gravityTrajectoryRate G m r 0 x dx) x = 0 := by
  have key : dot (gravityTrajectoryRate G m r 0 x dx) x =
      (-(G * m) / r ^ 3) * dot x dx := by
    simp only [gravityTrajectoryRate, sub, scale, dot]
    ring
  rw [key, horth, mul_zero]

/-- 在核力假设下，标量耦合给出的力与径向正交。 -/
theorem nuclearForce_tangential {D : Vec3 ℝ} {G m r : ℝ} {x dx : Vec3 ℝ} (c : ℝ)
    (h : NuclearFieldHypothesis D G m r 0 x dx) (horth : dot x dx = 0) :
    dot (nuclearForce m c D) x = 0 := by
  rw [h]
  have key : dot (nuclearForce m c (gravityTrajectoryRate G m r 0 x dx)) x =
      (m * c) * dot (gravityTrajectoryRate G m r 0 x dx) x := by
    simp only [nuclearForce, scale, dot]
    ring
  rw [key, gravityRate_dot_radius G m r x dx horth, mul_zero]

/-- 标量耦合不可能给出径向力：`F = a·x`（a≠0）与切向性矛盾。 -/
theorem no_radial_from_scalar_coupling {D : Vec3 ℝ} {G m r a c : ℝ} {x dx : Vec3 ℝ}
    (h : NuclearFieldHypothesis D G m r 0 x dx) (horth : dot x dx = 0)
    (ha : a ≠ 0) (hx : normSq x ≠ 0) (heq : nuclearForce m c D = scale a x) : False := by
  have h0 := nuclearForce_tangential c h horth
  rw [heq] at h0
  have key : dot (scale a x) x = a * normSq x := by
    simp only [scale, dot, normSq]
    ring
  rw [key] at h0
  exact (mul_ne_zero ha hx) h0

/-- 静止轨迹上核力为零。 -/
theorem nuclearForce_at_rest {D : Vec3 ℝ} {G m r : ℝ} {x : Vec3 ℝ} (c : ℝ)
    (h : NuclearFieldHypothesis D G m r 0 x ⟨0, 0, 0⟩) :
    nuclearForce m c D = ⟨0, 0, 0⟩ := by
  have hD : D = ⟨0, 0, 0⟩ := nuclear_hypothesis_at_rest h
  rw [hD]
  simp only [nuclearForce, scale, mul_zero]

/-- 定半径运动中，核力与速度成正比：`F = m·c·(-Gm/r³)·v`。 -/
theorem nuclearForce_constant_radius {D : Vec3 ℝ} {G m r : ℝ} {x dx : Vec3 ℝ} (c : ℝ)
    (h : NuclearFieldHypothesis D G m r 0 x dx) :
    nuclearForce m c D = scale (m * c * (-(G * m) / r ^ 3)) dx := by
  have hD : D = scale (-(G * m) / r ^ 3) dx := nuclear_hypothesis_constant_radius h
  rw [hD]
  simp only [nuclearForce, scale]
  congr 1 <;> ring

/-- 因此核力的模长与速度的模长成正比。 -/
theorem nuclearForce_normSq_constant_radius {D : Vec3 ℝ} {G m r : ℝ} {x dx : Vec3 ℝ}
    (c : ℝ) (h : NuclearFieldHypothesis D G m r 0 x dx) :
    normSq (nuclearForce m c D) =
      (m * c * (-(G * m) / r ^ 3)) ^ 2 * normSq dx := by
  rw [nuclearForce_constant_radius c h, normSq_scale]

end ZhangUnifiedField
