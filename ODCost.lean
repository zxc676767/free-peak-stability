import ODVary
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

def value (G H L : ℕ → Profile₂) (δ : ℕ → ℝ) (j : ℕ) (ω : Dir 2) :=
  |LY.diff G H δ j ω-LY.diff G L δ j ω| * (((H j).r ω+(L j).r ω)/2)

theorem value_eq (G H L : ℕ → Profile₂) (δ : ℕ → ℝ) {j : ℕ} (hd : 0<δ j) :
    cost volume (H j).body (L j).body/δ j = ∫ ω, value G H L δ j ω ∂σ 2 := by
  rw [cost_eq,← integral_div]
  apply integral_congr_ae
  filter_upwards [(H j).ray,(L j).ray] with ω h₁ h₂
  rw [show Module.finrank ℝ (Space 2)=2 by simp [Space,finrank_euclideanSpace]]
  have ha : 0<((H j).r ω+(L j).r ω)/2 := half_pos (add_pos h₁.1 h₂.1)
  unfold primitive value LY.diff
  norm_num only [Nat.cast_ofNat]
  rw [← abs_of_pos ha,← abs_mul,← abs_of_pos hd,← abs_div]
  simp only [abs_of_pos hd]
  congr 1
  ring

theorem value_bound (hg : closeTo K G) (ha : 0≤A) (hb : 0≤B)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j))
    (l : ∀ j, Perturb (G j) (L j) B (δ j) (g j)) :
    ∃ T : ℝ, ∀ᶠ j in atTop, ∀ᵐ ω ∂σ 2, ‖value G H L δ j ω‖ ≤ T := by
  obtain ⟨M,hM,hu⟩ := profile_bound K
  have he : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ 2, (G j).r ω ≤ M :=
    (hu G hg).mono fun j hj => hj.mono fun ω hω => hω.1
  refine ⟨(M*A+M*B)*((M+M*A+(M+M*B))/2),?_⟩
  filter_upwards [envelope ha hd ht h he,envelope hb hd ht l he] with j h₁ h₂
  filter_upwards [h₁,h₂] with ω hx hy
  rw [value,Real.norm_eq_abs,abs_mul,abs_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add hx.1 hy.1))
    (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hx.2 hy.2)) zero_le_two)
    (by positivity) (by positivity)

end Planar.OD
