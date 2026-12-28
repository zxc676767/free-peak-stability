import LDMove

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

variable {K : Profile μ} {G H F : ℕ → Profile μ}
    {δ a : ℕ → ℝ} {b : ℕ → E} {A B : ℝ}

def correction (K : Profile μ) (a : ℝ) (b : E) (ω : S) :=
  (K.r ω)^(dim E) * (normal K ω b + a)

def affineField (K F G : Profile μ) (δ a : ℝ) (b : E) (ω : S) :=
  term false K F G ω/δ - correction K a b ω

theorem correction_bound (K : Profile μ) (A : ℝ) :
    ∃ C : ℝ, ∀ᵐ ω ∂μ.toSphere, ∀ (a : ℝ) (b : E),
      ‖b‖ ≤ A → |a| ≤ A → |correction K a b ω| ≤ C := by
  obtain ⟨M,hM,h⟩ := profile_bound K
  obtain ⟨_,hk⟩ := (h (fun _ => K) (by simp [closeTo])).exists
  refine ⟨M^(dim E)*(M*A + A),?_⟩
  filter_upwards [hk,K.ray,normal_ae K] with ω hw hr hn
  intro a b hb ha
  rw [correction,abs_mul,abs_pow,abs_of_pos hr.1]
  refine mul_le_mul (pow_le_pow_left₀ hr.1.le hw.1 _) ?_ (abs_nonneg _) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (((normal K ω).le_opNorm b).trans
    (mul_le_mul (hw.2 _ hn.1) hb (norm_nonneg _) hM.le)) ha)

theorem correction_int (K : Profile μ) (a : ℝ) (b : E) :
    Integrable (correction K a b) μ.toSphere := by
  obtain ⟨C,hC⟩ := correction_bound K (max ‖b‖ |a|)
  refine (integrable_const C).mono' ?_ ?_
  · exact (((rad_meas K).pow_const _).mul
      ((normal_meas K b).add aemeasurable_const)).aestronglyMeasurable
  filter_upwards [hC] with ω hw
  exact hw _ _ (le_max_left _ _) (le_max_right _ _)

theorem field_int (K F G : Profile μ) (δ a : ℝ) (b : E) :
    Integrable (affineField K F G δ a b) μ.toSphere :=
  ((term_int false K F G).div_const δ).sub (correction_int K a b)

theorem field_error (F : ℕ → Profile μ) (hG : closeTo K G)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (hB : ∀ᶠ j in atTop, ‖b j‖ ≤ A ∧ |a j| ≤ A)
    (hh : ∀ᶠ j in atTop, Trial (G j) (H j) (δ j) (a j) (b j)) :
    Tendsto (fun j => ∫ ω, |term false K (F j) (H j) ω/δ j-
      affineField K (F j) (G j) (δ j) (a j) (b j) ω| ∂μ.toSphere) atTop (𝓝 0) := by
  obtain ⟨hH,ht⟩ := trial_near hG hδ hd hB hh
  obtain ⟨M,hM,h⟩ := profile_bound K
  obtain ⟨_,hk⟩ := (h (fun _ => K) (by simp [closeTo])).exists
  obtain ⟨C,hC⟩ := trial_envelope hG hH hδ hB ht
  have hl := (trial_L1 hG hH hδ hB ht).const_mul (M^(dim E-1))
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [hC] with j hj
  have hi : Integrable (trialError K (G j) (H j) (δ j) (a j) (b j)) μ.toSphere := by
    refine (integrable_const C).mono' ?_ hj
    exact ((((rad_meas (H j)).sub (rad_meas (G j))).div_const _).sub
      ((rad_meas K).mul ((normal_meas K (b j)).add aemeasurable_const))).aestronglyMeasurable
  rw [← integral_const_mul]
  refine integral_mono_ae (((term_int false K (F j) (H j)).div_const _).sub
    (field_int K (F j) (G j) _ _ _)).abs (hi.abs.const_mul _) ?_
  filter_upwards [hk,K.ray] with ω hw hr
  letI : Nontrivial E := ⟨ω.1,0,fun h => by simpa [h] using norm_eq_of_mem_sphere ω⟩
  have he : term false K (F j) (H j) ω/δ j-
      affineField K (F j) (G j) (δ j) (a j) (b j) ω =
      -((K.r ω)^(dim E-1) * trialError K (G j) (H j) (δ j) (a j) (b j) ω) := by
    simp only [affineField,term,linearTerm,correction,trialError,Bool.false_eq_true,if_false]
    rw [show (K.r ω)^(dim E) = (K.r ω)^(dim E-1) * K.r ω by
      rw [← pow_succ,Nat.sub_add_cancel (show 1≤dim E from Module.finrank_pos)]]
    ring
  simp only [Pi.sub_apply,he,abs_neg,abs_mul,abs_pow,abs_of_pos hr.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hw.1 _) (abs_nonneg _)

end Planar.LD

