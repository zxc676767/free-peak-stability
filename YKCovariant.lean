import YKResult
import YRTrial
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

def waste (A B : Set (Space n)) := volume.real (upper A B \ (A∪B))

theorem waste_nonneg (A B : Set (Space n)) : 0≤waste A B := measureReal_nonneg

theorem waste_self (ha : PR.Solid A) : waste A A=0 := by
  have he : upper A A ⊆ A := closedConvexHull_min (union_subset le_rfl le_rfl)
    ha.convex ha.compact.isClosed
  simp [waste,diff_eq_empty.mpr he]

theorem waste_comm (A B : Set (Space n)) : waste A B=waste B A := by
  rw [waste,waste,upper,upper,union_comm]

theorem waste_shell (ha : PR.Solid A) (hb : PR.Solid B) (z : Space n) (hκ : 0<k₀) :
    waste (shell A z k₀) (shell B z k₀) ≤ k₀^n*waste A B := by
  have hs := QB.shell_body (solid ha hb) hκ z
  have h₀ : upper (shell A z k₀) (shell B z k₀) ⊆ shell (upper A B) z k₀ :=
    closedConvexHull_min (union_subset (image_mono (left A B)) (image_mono (right A B)))
      hs.convex hs.compact.isClosed
  have h₁ : upper (shell A z k₀) (shell B z k₀) \ (shell A z k₀ ∪ shell B z k₀) ⊆
      shell (upper A B \ (A∪B)) z k₀ := by
    rintro y ⟨hy,h⟩
    obtain ⟨w,hw,rfl⟩ := h₀ hy
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    rintro (h'|h')
    · exact h (.inl ⟨w,h',rfl⟩)
    exact h (.inr ⟨w,h',rfl⟩)
  rw [waste,waste,←shell_vol _ z hκ.le]
  exact measureReal_mono h₁ (measure_ne_top_of_subset
    (image_mono diff_subset) hs.compact.measure_lt_top.ne)

theorem compose (A : Set (Space n)) (x z : Space n) (hκ : 0<k₀) (b : ℝ) :
    shell (shell A (k₀⁻¹ • (x-z)) (b/k₀)) z k₀ = shell A x b := by
  rw [BL.shell,BL.shell,BL.shell,image_image]
  apply congrArg (fun f : Space n → Space n => f '' A)
  funext p
  rw [smul_add,smul_inv_smul₀ hκ.ne',smul_smul,mul_div_cancel₀ _ hκ.ne',←add_assoc,
    add_sub_cancel]

end Planar.YK
