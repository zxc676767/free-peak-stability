import ODPerturb
import ODTwo
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}
variable {X Y : ℕ → Set (Space 2)} {U : Dual 2 → ℝ} {a : ℕ → Dual 2 → ℝ}

/-- A common compact set of tests controls all the polar constraints. -/
theorem polar_compact (hg : closeTo K G) :
    ∃ S : Set (Dual 2), IsCompact S ∧ ∀ᶠ j in atTop, bodyPolar (G j).body ⊆ S := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds K.hi)
  have hi : (0:Space 2)∈interior (closedBall 0 r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  refine ⟨_,bodyPolar_compact hi,?_⟩
  filter_upwards [LV.interior_capture K.hk K.nonempty (fun j => solid (G j)) hg
    (isCompact_closedBall _ _) hb] with j hj
  exact fun _ hp _ hx => hp _ (hj hx)

def BoundedOnCompacts (a : ℕ → Dual 2 → ℝ) : Prop :=
  ∀ S : Set (Dual 2), IsCompact S →
    ∃ M>0, ∀ᶠ j in atTop, ∀ p∈S, |a j p|≤M

def Motion (G : ℕ → Profile₂) (X : ℕ → Set (Space 2)) (δ : ℕ → ℝ)
    (a : ℕ → Dual 2 → ℝ) : Prop :=
  (∀ j, PR.Solid (X j)) ∧ (∀ j p, supVal (X j) p=supVal (G j).body p+δ j*a j p) ∧
  BoundedOnCompacts a

theorem Motion.perturb (h : Motion G X δ a) (hg : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M>0, ∀ᶠ j in atTop, ∃ J : Profile₂, J.body=X j ∧
      Perturb (G j) J M (δ j) (fun p _ => a j p) := by
  obtain ⟨S,hS,hs⟩ := polar_compact hg
  obtain ⟨M,hM,hu⟩ := h.2.2 S hS
  have hl := ht.mul_const M
  rw [zero_mul] at hl
  refine ⟨M,hM,?_⟩
  filter_upwards [hs,hu,hl.eventually_lt_const zero_lt_one] with j h₁ h₂ h₃
  exact realize (h.1 j) (h.2.1 j) (hd j) h₃ (fun _ hp => h₂ _ (h₁ hp))

end Planar.OD
