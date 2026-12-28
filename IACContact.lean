import IACTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

theorem scalar_contact {b f : ℕ → ℝ} {u v : ℝ} (hd : ∀ j, 0<d j)
    (ht : Tendsto d atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 u))
    (hf : Tendsto f atTop (𝓝 v)) (hm : ∀ j, b j≤1) (hc : u=1 → 0≤v) :
    Tendsto (fun j => max ((b j-1)/d j - f j) 0) atTop (𝓝 0) := by
  rcases (le_of_tendsto hb (Eventually.of_forall hm)).eq_or_lt with h|h
  · have hl := hf.neg.max (tendsto_const_nhds (x:=(0:ℝ)))
    rw [max_eq_right (neg_nonpos.mpr (hc h))] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => le_max_right _ _) (fun j => max_le_max ?_ le_rfl)
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm j)) (hd j).le
    linarith only [hu]
  have hl := (ht.mul hf).const_add 1
  rw [zero_mul,add_zero] at hl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb.eventually_lt hl h] with j hj
  exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (hd j)).mpr
    (by linarith only [hj])))).symm

/-- It suffices to impose the sign on the normal stratum incident to x.
The point may lie on the limiting boundary. -/
theorem contact_limit [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j)) (hS : Near K S)
    (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (hZ : Tendsto Z atTop (𝓝 x)) (hm : ∀ j, Z j∈S j)
    (ha : 0<A) (hc : Continuous D) (hb : ∀ j, ∀ p∈bodyPolar (S j), |D p|≤A)
    (hsign : ∀ᵐ ω ∂σ n, nu K 0 ω x=1 → 0≤field K D ω) :
    Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (field (S j) D) ω ∂σ n)
      atTop (𝓝 0) := by
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A)
    (Eventually.of_forall fun j => ?_) (Eventually.of_forall fun j => ?_) (integrable_const A) ?_
  · exact (violation_integrable (hs j) (hz j)
      (field_integrable (hs j) (hz j) hc (hb j)).1 _ _).aestronglyMeasurable
  · filter_upwards [sphere_touch (hs j) (hz j),field_bound (hs j) (hz j) (hb j)] with ω hw hb'
    have hp := (sup_mem (hs j) (hm j) _).trans_eq hw.support
    have hu := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (hd j).le
    rw [Real.norm_eq_abs,violation,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hu,(abs_le.mp hb').1]) ha.le
  filter_upwards [(hS.normals hk hs hi).1,hsign,
    ae_all_iff.mpr (fun j => sphere_touch (hs j) (hz j))] with ω hω hsign' hw
  have he : Continuous (fun q : Dual n × Space n => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact scalar_contact hd ht ((he.tendsto _).comp (hω.prodMk_nhds hZ)) ((hc.tendsto _).comp hω)
    (fun j => (sup_mem (hs j) (hm j) _).trans_eq (hw j).support) hsign'

end Planar.IAC
