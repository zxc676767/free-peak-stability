import LYResult
import OAResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
abbrev Profile₂ := LD.Profile (volume : Measure (Space 2))
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

theorem polar_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j)) (hw : TraceLimit K b w) :
    ∀ᵐ ω ∂σ 2, Tendsto (fun j => (H j).r ω) atTop (𝓝 (K.r ω)) := by
  filter_upwards [close_radial hg,LY.pointwise hg hd ht h hw] with ω hr hl
  have hi := hr.add (hl.mul ht)
  rw [mul_zero,add_zero] at hi
  refine hi.congr' (Eventually.of_forall fun j => ?_)
  simp only [LY.diff,div_mul_cancel₀ _ (hd j).ne',add_sub_cancel]

theorem envelope (ha : 0≤A) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j))
    (hm : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ 2, (G j).r ω ≤ M) :
    ∀ᶠ j in atTop, ∀ᵐ ω ∂σ 2, |LY.diff G H δ j ω|≤M*A ∧ |(H j).r ω|≤M+M*A := by
  filter_upwards [hm,ht.eventually_lt_const zero_lt_one] with j hj hj'
  filter_upwards [hj,(G j).ray,(H j).ray] with ω hk h₁ h₂
  have h₃ : |LY.diff G H δ j ω| ≤ M*A :=
    (LY.bounded (h j) (hd j) h₁ h₂).trans (mul_le_mul_of_nonneg_right hk ha)
  refine ⟨h₃,?_⟩
  have hl := (abs_le.mp h₃).2
  rw [LY.diff,div_le_iff₀ (hd j)] at hl
  rw [abs_of_pos h₂.1]
  linarith only [hl,hk,mul_le_mul_of_nonneg_left hj'.le ((abs_nonneg _).trans h₃)]

end Planar.OD
