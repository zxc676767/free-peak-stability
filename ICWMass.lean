import YJResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

theorem move_bound (hk : PR.Solid K) (hz : 0∈interior K) (A : ℝ) :
    ∃ D : ℝ, ∀ᵐ ω ∂σ n, ∀ (r : ℝ) (y : Space n),
      ‖y‖ ≤ A → |r| ≤ A → |power K ω*(r+nu K 0 ω y)| ≤ D := by
  obtain ⟨D,hD⟩ := LD.correction_bound (prof hk hz) A
  refine ⟨D,?_⟩
  filter_upwards [hD] with ω hω
  intro r y hy hr
  have h := hω r y hy hr
  rw [nu,dif_pos (show PR.Solid K ∧ 0∈interior K from ⟨hk,hz⟩)]
  change |((gauge (center K 0) ω.1)⁻¹)^Module.finrank ℝ (Space n)*
      (LD.normal (prof hk hz) ω y+r)|≤D at h
  rw [center_id,show Module.finrank ℝ (Space n)=n from finrank_euclideanSpace_fin,add_comm] at h
  exact h

/-- Simultaneous parameter continuity on any fixed angular subset, including
the possibly non-Borel contact set of a selected normal. -/
theorem mass_limit (h : Motion K S H d F) (C : Set (Dir n))
    {B : ℕ → ℝ} {X : ℕ → Space n} (hb : Tendsto B atTop (𝓝 b)) (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun j => ∫ ω in C, max (-(YJ.residual K F (B j) (X j) ω)) 0 ∂σ n) atTop
      (𝓝 (∫ ω in C, max (-(YJ.residual K F b x ω)) 0 ∂σ n)) := by
  let A := max |b| ‖x‖ + 1
  have h₁ : ∀ᶠ j in atTop, |B j| ≤ A :=
    (hb.abs.eventually_lt_const ((le_max_left _ ‖x‖).trans_lt (lt_add_one _))).mono
      (fun _ hj => hj.le)
  have h₂ : ∀ᶠ j in atTop, ‖X j‖ ≤ A :=
    (hx.norm.eventually_lt_const ((le_max_right |b| _).trans_lt (lt_add_one _))).mono
      (fun _ hj => hj.le)
  obtain ⟨D,hD⟩ := move_bound h.body h.interior A
  have hi := ((rate_int h.body h.interior h.square).abs.add (integrable_const (μ:=σ n) D))
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => |power K ω * F ω| + D)
    (Eventually.of_forall fun j => ?_) ?_ hi.restrict ?_
  · exact (((YJ.residual_int h (B j) (X j)).neg.pos_part).restrict (s:=C)).aestronglyMeasurable
  · filter_upwards [h₁,h₂] with j hj hk
    filter_upwards [ae_restrict_of_ae hD] with ω hω
    have hu := hω _ _ hk hj
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    refine (max_le (neg_le_abs _) (abs_nonneg _)).trans ?_
    rw [YJ.residual,mul_sub]
    exact (abs_sub _ _).trans (add_le_add le_rfl hu)
  · filter_upwards with ω
    have ht := ((nu K 0 ω).continuous.tendsto _).comp hx
    exact (((hb.add ht).const_sub (F ω)).const_mul (power K ω)).neg.max tendsto_const_nhds

end Planar.ICW
