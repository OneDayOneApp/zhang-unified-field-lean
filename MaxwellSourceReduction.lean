import UnifiedField
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

namespace ZhangUnifiedField

section

variable {K M : Type} [Ring K] [AddCommGroup M] [Module K M]

/-- The derivative columns can contain distributions. The only operations on
    their entries are addition and multiplication by a scalar. -/
def axisMagneticColumn (β : K) (value : Vec3 M) : Vec3 M :=
  ⟨0, -(β • value.z), β • value.y⟩

def moduleDivergence (D : Vec3 (Vec3 M)) : M :=
  D.x.x + D.y.y + D.z.z

def moduleCurl (D : Vec3 (Vec3 M)) : Vec3 M :=
  ⟨D.y.z - D.z.y, D.z.x - D.x.z, D.x.y - D.y.x⟩

/-- For a uniformly translating field, Ampère's equation follows from
    Gauss's law and the longitudinal current relation. Here E lists spatial
    derivatives, ∂ₜE is −β∂ₓE, and ρ is charge density divided by ε. The
    statement also applies when all derivative entries are distributions. -/
theorem ampere_from_gauss_for_translation (β : K) (E : Vec3 (Vec3 M)) (ρ : M)
    (gauss : moduleDivergence E = ρ) :
    let B : Vec3 (Vec3 M) :=
      ⟨axisMagneticColumn β E.x, axisMagneticColumn β E.y, axisMagneticColumn β E.z⟩
    let dtE : Vec3 M := ⟨-(β • E.x.x), -(β • E.x.y), -(β • E.x.z)⟩
    moduleCurl B = ⟨dtE.x + β • ρ, dtE.y, dtE.z⟩ := by
  rw [← gauss]
  simp only [moduleCurl, moduleDivergence, axisMagneticColumn, smul_add]
  congr 1 <;> abel

/-- Faraday's longitudinal component implies the magnetic Gauss equation
    for the same construction, because the longitudinal magnetic field is zero. -/
theorem magnetic_gauss_from_longitudinal_faraday (β : K) (E : Vec3 (Vec3 M))
    (faraday : (moduleCurl E).x = 0) :
    moduleDivergence
      ⟨axisMagneticColumn β E.x, axisMagneticColumn β E.y, axisMagneticColumn β E.z⟩ = 0 := by
  have h : E.y.z = E.z.y := sub_eq_zero.mp faraday
  simp [moduleDivergence, axisMagneticColumn, h]

end

end ZhangUnifiedField
