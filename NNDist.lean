import NNDelta

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open LW HG BL
variable {U V W : Set (Space n)} {z : Space n} {K : ℝ}
theorem translate (hn : 0<n) (hu : PR.Solid U) (h₀ : 0∈U) (B C : ℝ → Set (Space n))
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), PR.Solid (B t) ∧ IsCompact (C t) ∧ JS.mix U (B t) (1/2)⊆C t)
    (hb : Tendsto (fun t => volume.real (B t)) (𝓝[>] 0) (𝓝 (volume.real U)))
    (ht : Tendsto (fun t => |volume.real (B t)-volume.real U|/t^2) (𝓝[>] 0) (𝓝 0))
    (hc : Tendsto (fun t => |volume.real (C t)-volume.real U|/t^2) (𝓝[>] 0) (𝓝 0)) :
    ∃ w : ℝ → Space n, Tendsto (fun t => delta (shell U (w t) 1) (B t)/t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := LU.scaled hn
  have he : ∀ t : ℝ, ∃ w, PR.Solid (B t) → factor U (B t)*(err U (B t) w)^2 ≤
      K*(volume.real (JS.mix U (B t) (1/2))-(scale U (B t) (1/2))^n) := by
    intro t
    by_cases h : PR.Solid (B t)
    · obtain ⟨w,hw⟩ := hk U (B t) hu h
      exact ⟨w,fun _ => (hw (1/2) ⟨by norm_num,by norm_num⟩).2⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose w hw using he
  have hrad : Tendsto (fun t => rad (B t)) (𝓝[>] 0) (𝓝 (rad U)) :=
    hb.rpow_const (Or.inl hu.pos.ne')
  have hp : 0<factor U U := by
    have hp := rad_pos hu
    unfold factor scale
    have hf : (0:ℝ)<1-1/2 := by norm_num
    positivity
  have hf : Tendsto (fun t => factor U (B t)) (𝓝[>] 0) (𝓝 (factor U U)) := by
    let f (r : ℝ) := (n:ℝ)*((1/2)*rad U+(1-1/2)*r)^(n-1)*min ((1/2)*rad U) ((1-1/2)*r)
    exact (show Continuous f by unfold f;fun_prop).continuousAt.tendsto.comp hrad
  have hk' := (((hc.add ht).const_mul K).div hf hp.ne').sqrt
  simp only [add_zero,mul_zero,zero_div,Real.sqrt_zero] at hk'
  have hδ := (ht.mul (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds)).add (hk'.mul hb)
  simp only [zero_mul,add_zero] at hδ
  refine ⟨w,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t h
    exact div_nonneg (delta_nn _ _) (show 0<t from h).le
  filter_upwards [hs,self_mem_nhdsWithin,hf.eventually_const_lt hp] with t h ht' hF
  change 0<t at ht'
  have hh := control hn hu h.1 h.2.1 h.2.2 hK (hw t h.1)
  refine (div_le_div_of_nonneg_right (unscale hn hu h.1 h₀ (w t)) ht'.le).trans ?_
  simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply]
  rw [add_div, mul_div_right_comm,show |volume.real (B t)-volume.real U|/t^2*t=
    |volume.real (B t)-volume.real U|/t by field_simp;ring]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_right ?_ h.1.pos.le
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos ht') hF,←add_div]
  field_simp
  linarith only [hh]

end Planar.NN
