import NIResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {f : ℝ → ℝ} {c : ℝ}

/-- A continuous branch near zero with a positive quadratic coefficient
can be matched to every small positive deficit. Monotonicity is unnecessary. -/
theorem invert (hc : 0<c) (hcont : ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt f t)
    (hf : Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 c)) :
    ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), f (g ε)=ε) ∧
      Tendsto (fun ε => g ε/Real.sqrt ε) (𝓝[>] 0) (𝓝 (1/Real.sqrt c)) := by
  have hf₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he := hf.mul ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).pow 2)
    simp only [id_eq,zero_pow (show (2:ℕ)≠0 by decide),mul_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (show 0<t from ht).ne')
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hcont
  let b : ℝ → ℝ := fun ε => Real.sqrt (ε/(c/2))
  have hb : Tendsto b (𝓝[>] 0) (𝓝[>] 0) := by
    have hu := (show Continuous b by unfold b; fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0) |>.tendsto
    rw [show b 0=0 by simp [b]] at hu
    refine tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact Real.sqrt_pos.mpr (div_pos he (by positivity))
  let Good := fun ε t : ℝ => 0<t ∧ t≤b ε ∧ f t=ε
  have hE : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ t, Good ε t := by
    filter_upwards [self_mem_nhdsWithin,hb.eventually self_mem_nhdsWithin,
      hb.eventually (hf.eventually_const_lt (half_lt_self hc)),
      (hb.mono_right nhdsWithin_le_nhds).eventually_lt_const hδ] with ε he ht hv hu
    change 0<ε at he
    change 0<b ε at ht
    have he' : ε<f (b ε) := by
      have hv' := (lt_div_iff₀ (sq_pos_of_pos ht)).mp hv
      rwa [show (b ε)^2=ε/(c/2) from Real.sq_sqrt (by positivity),
        mul_div_cancel₀ _ (half_pos hc).ne'] at hv'
    obtain ⟨x,hx,hx',hx''⟩ := (eventually_mem_nhdsWithin.and
      (((eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds).and (hf₀.eventually_lt_const he))).exists
    change 0<x at hx
    have h : ContinuousOn f (Icc x (b ε)) := by
      intro t h
      have ht₀ := hx.trans_le h.1
      apply ContinuousAt.continuousWithinAt
      apply hδ'
      exact ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht₀];exact h.2.trans_lt hu,ht₀⟩
    obtain ⟨t,h₁,h₂⟩ := intermediate_value_Icc hx'.le h (show ε∈Icc _ _ from ⟨hx''.le,he'.le⟩)
    exact ⟨t,hx.trans_le h₁.1,h₁.2,h₂⟩
  let g := fun ε => if h : ∃ t, Good ε t then h.choose else 0
  have hg : ∀ᶠ ε in 𝓝[>] (0:ℝ), Good ε (g ε) := hE.mono fun ε he => by
    unfold g
    rw [dif_pos he]
    exact he.choose_spec
  have hg' : Tendsto g (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hg.mono fun _ h => h.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hb.mono_right nhdsWithin_le_nhds) (hg.mono fun _ h => h.1.le) (hg.mono fun _ h => h.2.1)
  refine ⟨g,hg',hg.mono fun _ h => h.2.2,?_⟩
  have hu := tendsto_const_nhds (x:=(1:ℝ)) |>.div
    (hf.comp hg').sqrt (Real.sqrt_pos.mpr hc).ne'
  refine hu.congr' ?_
  filter_upwards [hg,self_mem_nhdsWithin] with ε h he
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [h.2.2,Real.sqrt_div (show 0<ε from he).le,Real.sqrt_sq h.1.le,one_div,inv_div]

end Planar.NI
