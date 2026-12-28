import ODCost
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

def signed (G H L : ℕ → Profile₂) (δ : ℕ → ℝ) (j : ℕ) (ω : Dir 2) :=
  (LY.diff G H δ j ω-LY.diff G L δ j ω) * (((H j).r ω+(L j).r ω)/2)

theorem signed_eq (G H L : ℕ → Profile₂) (δ : ℕ → ℝ) (j : ℕ) :
    (volume.real (H j).body-volume.real (L j).body)/δ j = ∫ ω, signed G H L δ j ω ∂σ 2 := by
  rw [LD.mass,LD.mass,← integral_sub (primitive_int _) (primitive_int _),← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  rw [show Module.finrank ℝ (Space 2)=2 by simp [Space,finrank_euclideanSpace]]
  unfold primitive signed LY.diff
  norm_num only [Nat.cast_ofNat]
  ring

theorem signed_cost (hg : closeTo K G) (ha : 0≤A) (hb : 0≤B)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j))
    (l : ∀ j, Perturb (G j) (L j) B (δ j) (g j))
    (hw : TraceLimit K b w) (hf : TraceLimit K g f) :
    Tendsto (fun j => (volume.real (H j).body-volume.real (L j).body) /δ j) atTop
      (𝓝 (∫ ω, (K.r ω)^2*(w ω-f ω) ∂σ 2)) := by
  obtain ⟨T,hT⟩ := value_bound hg ha hb hd ht h l
  have hm (j) : AEStronglyMeasurable (signed G H L δ j) (σ 2) := by
    have hm (V : ℕ → Profile₂) : AEMeasurable (LY.diff G V δ j) (σ 2) :=
      ((rad_meas (V j)).sub (rad_meas (G j))).div_const _
    exact (((hm H).sub (hm L)).mul
      (((rad_meas (H j)).add (rad_meas (L j))).div_const _)).aestronglyMeasurable
  have hp : ∀ᵐ ω ∂σ 2, Tendsto (fun j => signed G H L δ j ω) atTop
      (𝓝 ((K.r ω)^2*(w ω-f ω))) := by
    filter_upwards [LY.pointwise hg hd ht h hw,LY.pointwise hg hd ht l hf,
      polar_limit hg hd ht h hw,polar_limit hg hd ht l hf] with ω h₁ h₂ h₃ h₄
    have he := (h₁.sub h₂).mul ((h₃.add h₄).div_const 2)
    simp only [← mul_sub,show K.r ω*(w ω-f ω) *((K.r ω+K.r ω)/2)=
      (K.r ω)^2*(w ω-f ω) by ring] at he
    exact he
  have hT' : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ 2, ‖signed G H L δ j ω‖≤T := by
    filter_upwards [hT] with j hj
    filter_upwards [hj] with ω hω
    simpa only [Real.norm_eq_abs,signed,value,abs_mul,abs_abs] using hω
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => T)
    (Eventually.of_forall hm) hT' (integrable_const _) hp).congr' ?_
  exact Eventually.of_forall fun j => (signed_eq G H L δ j).symm

end Planar.OD
