import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# 一维光滑截断与网格单位分解

`Real.smoothTransition` 是 Mathlib 提供的 `C^∞` 过渡函数：在 `x ≤ 0` 上为 0，
在 `1 ≤ x` 上为 1，且单调。

本文件构造：

* `hat k x = smoothTransition (x - k) - smoothTransition (x - k - 1)`：支撑在 `(k, k+2)` 的
  非负光滑“帽”，沿 `k ∈ ℤ` 求和为 1；
* 有限和形式：`∑_{k<N} hat k x = smoothTransition x - smoothTransition (x - N)`。

这是把“盒子上的弱形式”推广到“任意避开奇点的紧支撑”的第一块：
把检验函数按网格切成有限多块。
-/

namespace ZhangUnifiedField

open scoped BigOperators

/-- 网格上的光滑帽函数。 -/
noncomputable def hat (k : ℤ) (x : ℝ) : ℝ :=
  Real.smoothTransition (x - k) - Real.smoothTransition (x - k - 1)

theorem hat_nonneg (k : ℤ) (x : ℝ) : 0 ≤ hat k x := by
  unfold hat
  have h := Real.smoothTransition.monotone (by linarith : x - ↑k - 1 ≤ x - ↑k)
  linarith

theorem hat_eq_zero_of_le {k : ℤ} {x : ℝ} (h : x ≤ k) : hat k x = 0 := by
  unfold hat
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : x - ↑k ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : x - ↑k - 1 ≤ 0)]
  ring

theorem hat_eq_zero_of_ge {k : ℤ} {x : ℝ} (h : k + 2 ≤ x) : hat k x = 0 := by
  unfold hat
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - ↑k),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - ↑k - 1)]
  ring

/-- 有限网格上的求和（望远镜）。 -/
theorem sum_hat_range (N : ℕ) (x : ℝ) :
    (Finset.range N).sum (fun k => hat k x)
      = Real.smoothTransition x - Real.smoothTransition (x - N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold hat
    push_cast
    ring

end ZhangUnifiedField
