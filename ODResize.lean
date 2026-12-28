import ODRaw
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {X Y : Set (Space 2)} {r t : ℝ}
open JS LP

open LT
abbrev planeMap := Space 2 ≃L[ℝ] Space 2

def resized (A : Set (Space 2)) (e : planeMap) (z : Space 2) (a : ℝ) :=
  aff e z '' {x | a • x ∈ A}

theorem resized_mem (A : Set (Space 2)) (e : planeMap) (z x : Space 2) (a : ℝ) :
    x∈resized A e z a ↔ a • e.symm (x-z) ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [aff] using (show a • y∈A from hy)
  intro h
  exact ⟨_,h,by simp [aff]⟩

theorem resized_support {e : planeMap} {z : Space 2} {a : ℝ}
    (hX : PR.Solid X) (ha : 0<a) (p : Dual 2) :
    supVal (resized X e z a) p = p z + supVal X (p.comp e.toContinuousLinearMap)/a := by
  let L := p.comp e.toContinuousLinearMap
  obtain ⟨y,hy,ht,hm⟩ := sup_bound hX L
  rw [show supVal X (p.comp e.toContinuousLinearMap) = L y from ht]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨aff e z (a⁻¹ • y),⟨_,?_,rfl⟩,?_⟩
    · change a • a⁻¹ • y ∈ X
      rwa [smul_inv_smul₀ ha.ne']
    simp [aff,L,div_eq_inv_mul]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have h := hm (a • x) hx
  rw [map_smul,smul_eq_mul] at h
  rw [aff,map_add]
  exact add_le_add_left ((le_div_iff₀' ha).mpr h) _

end Planar.OD
