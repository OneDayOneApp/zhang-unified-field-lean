import FieldBox

/-!
# 盒壳的阶梯分解（切壳的地基）

把“外层盒子挖去内层盒子”的区域写成六个阶梯砖块：

开坐标 `x ↦ (x₀,x₁,x₂)`，外层 `∏[aᵢ,bᵢ]`，内层 `∏[cᵢ,dᵢ]`（逐坐标 `a ≤ c`、`d ≤ b`）。

按坐标顺序决策：若 `x₀ < c₀` 落在第一块；若 `x₀ > d₀` 落在第二块；否则 `x₀ ∈ [c₀,d₀]`，
再看 `x₁`：`x₁ < c₁` 第三块，`x₁ > d₁` 第四块；否则 `x₁ ∈ [c₁,d₁]`，
再看 `x₂`：`x₂ < c₂` 第五块，`x₂ > d₂` 第六块。

本文件只做集合层面的覆盖；面抵消与积分留待后续。
-/

namespace ZhangUnifiedField

open MeasureTheory

/-- 外层盒。 -/
def outerBox (a b : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := Set.Icc a b

/-- 内层盒。 -/
def innerBox (c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) := Set.Icc c d

/-- 第一块：`x₀ < c₀`。 -/
def brick1 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ x 0 < c 0}

/-- 第二块：`x₀ > d₀`。 -/
def brick2 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ d 0 < x 0}

/-- 第三块：`c₀ ≤ x₀ ≤ d₀` 且 `x₁ < c₁`。 -/
def brick3 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ c 0 ≤ x 0 ∧ x 0 ≤ d 0 ∧ x 1 < c 1}

/-- 第四块：`c₀ ≤ x₀ ≤ d₀` 且 `x₁ > d₁`。 -/
def brick4 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ c 0 ≤ x 0 ∧ x 0 ≤ d 0 ∧ d 1 < x 1}

/-- 第五块：`c₀ ≤ x₀ ≤ d₀`、`c₁ ≤ x₁ ≤ d₁` 且 `x₂ < c₂`。 -/
def brick5 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ c 0 ≤ x 0 ∧ x 0 ≤ d 0 ∧
    c 1 ≤ x 1 ∧ x 1 ≤ d 1 ∧ x 2 < c 2}

/-- 第六块：`c₀ ≤ x₀ ≤ d₀`、`c₁ ≤ x₁ ≤ d₁` 且 `x₂ > d₂`。 -/
def brick6 (a b c d : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ outerBox a b ∧ c 0 ≤ x 0 ∧ x 0 ≤ d 0 ∧
    c 1 ≤ x 1 ∧ x 1 ≤ d 1 ∧ d 2 < x 2}

/-- 壳覆盖：外层去掉内层，落在六块之一里。 -/
theorem shell_subset (a b c d : Fin 3 → ℝ) :
    outerBox a b \ innerBox c d ⊆
      {x | x ∈ brick1 a b c d ∨ x ∈ brick2 a b c d ∨ x ∈ brick3 a b c d ∨
        x ∈ brick4 a b c d ∨ x ∈ brick5 a b c d ∨ x ∈ brick6 a b c d} := by
  intro x hx
  rcases hx with ⟨hout, hnotin⟩
  by_cases h0c : x 0 < c 0
  · exact Or.inl ⟨hout, h0c⟩
  · by_cases h0d : d 0 < x 0
    · exact Or.inr (Or.inl ⟨hout, h0d⟩)
    · have hx0c : c 0 ≤ x 0 := le_of_not_gt h0c
      have hx0d : x 0 ≤ d 0 := le_of_not_gt h0d
      by_cases h1c : x 1 < c 1
      · exact Or.inr (Or.inr (Or.inl ⟨hout, hx0c, hx0d, h1c⟩))
      · by_cases h1d : d 1 < x 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hout, hx0c, hx0d, h1d⟩)))
        · have hx1c : c 1 ≤ x 1 := le_of_not_gt h1c
          have hx1d : x 1 ≤ d 1 := le_of_not_gt h1d
          by_cases h2c : x 2 < c 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hout, hx0c, hx0d, hx1c, hx1d, h2c⟩))))
          · have hx2c : c 2 ≤ x 2 := le_of_not_gt h2c
            have h2d : d 2 < x 2 := by
              by_contra h
              have hx2d : x 2 ≤ d 2 := le_of_not_gt h
              apply hnotin
              rw [innerBox, Set.mem_Icc]
              exact ⟨fun i => by fin_cases i <;> assumption,
                fun i => by fin_cases i <;> assumption⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hout, hx0c, hx0d, hx1c, hx1d, h2d⟩))))

/-- 内层盒⊂外层盒。 -/
theorem inner_subset_outer (a b c d : Fin 3 → ℝ) (hac : a ≤ c) (hdb : d ≤ b) :
    innerBox c d ⊆ outerBox a b := by
  intro x hx
  simp only [innerBox, outerBox, Set.mem_Icc] at hx ⊢
  exact ⟨fun i => le_trans (hac i) (hx.1 i), fun i => le_trans (hx.2 i) (hdb i)⟩

end ZhangUnifiedField

namespace ZhangUnifiedField

open MeasureTheory
