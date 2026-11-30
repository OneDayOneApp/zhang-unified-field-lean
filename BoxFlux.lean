import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# 盒子上的零通量（P2-11 的 (b) 起步）

Mathlib 的散度定理只在**轴对齐盒子**上成立：

`∫_盒子 div f = Σᵢ (∫_前i面 fᵢ - ∫_后i面 fᵢ)`

本文件给出后面一定要用的推论：若 `div f = 0` 在整个盒子上成立，
则通过盒子边界的净通量为零。这是把"远离电荷的区域无散"翻译成
"通过任何不含电荷的盒子边界的净通量为零"的那一步，
也是后续把"两球面之间的壳"切成盒子、做内部面抵消的零件。

注意它**不能**直接处理包住电荷的盒子（那里有奇点，散度定理的前提不成立）；
这正是 P2-11 仍未完成的 (b)(c) 部分。
-/

namespace MeasureTheory

open scoped Topology

/-- 无散场通过盒子边界的净通量为零。 -/
theorem flux_zero_of_divergence_free {a b : Fin 3 → ℝ} (hle : a ≤ b)
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    {s : Set (Fin 3 → ℝ)} (hs : s.Countable)
    (Hc : ContinuousOn f (Set.Icc a b))
    (Hd : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ s, HasFDerivAt f (f' x) x)
    (Hi : IntegrableOn (fun x => ∑ i, f' x (Pi.single i 1) i) (Set.Icc a b))
    (hdiv : ∀ x ∈ Set.Icc a b, ∑ i, f' x (Pi.single i 1) i = 0) :
    ∑ i : Fin 3,
      ((∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          f (Fin.insertNth i (b i) x) i) -
        ∫ x in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          f (Fin.insertNth i (a i) x) i) = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable (E := ℝ) (a := a) (b := b)
    hle f f' s hs Hc Hd Hi
  have hzero : (∫ x in Set.Icc a b, ∑ i, f' x (Pi.single i 1) i) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => hdiv x hx)]
    simp
  rw [hzero] at h
  exact h.symm

end MeasureTheory
