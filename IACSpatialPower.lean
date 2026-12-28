import IACSpatialNear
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
variable {R : ℝ} {g : Space n → ℝ}

set_option maxHeartbeats 450000 in
theorem spatial_power [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j))
    (hh : ∀ j, PR.Solid (H j)) (hw : ∀ j, 0∈interior (H j))
    (hS : Near K S) (hH : Near K H) (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (ha : 0<A) (hZ : Tendsto Z atTop (𝓝 x)) (hc : Continuous D) (hgc : Continuous g)
    (hp : ∀ j, LY.Perturb (chart (hs j) (hz j)) (chart (hh j) (hw j))
      A (d j) (fun p y => D p*g (y-Z j))) :
    Tendsto (fun j => ∫ ω, |(power (H j) ω-power (S j) ω)/d j-
      (n:ℝ)*power K ω*spatial_field K x D g ω| ∂σ n) atTop (𝓝 0) := by
  let J := prof hk hi
  let G := fun j => chart (hs j) (hz j)
  let V := fun j => chart (hh j) (hw j)
  have hJ : J.body=K := OP.center_id K
  have hG : LD.closeTo J G := by rw [LD.closeTo,hJ]; exact hS
  have hV : LD.closeTo J V := by rw [LD.closeTo,hJ]; exact hH
  have hl := LY.pointwise hG hd ht hp (spatial_trace hk hi hZ hc hgc)
  obtain ⟨M,hM,h⟩ := LD.profile_bound J
  let L := (n:ℝ)*M^(n-1)*(M*A)
  let q := fun j ω => (power (H j) ω-power (S j) ω)/d j
  let f := fun ω => (n:ℝ)*power K ω*spatial_field K x D g ω
  have hq : ∀ᵐ ω ∂σ n, Tendsto (fun j => q j ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hl,LD.close_radial hG,LD.close_radial hV] with ω hω hg hv
    rw [show f ω = (n:ℝ)*J.r ω^n*spatial_field K x D g ω by
      rw [show J.r ω^n=power K ω from QB.profile_power hk hi ω]]
    exact QB.power_tendsto hn hv hg hω
  have hm (j) : AEMeasurable (q j) (σ n) :=
    (((power_mass hn (hh j) (hw j)).1.sub (power_mass hn (hs j) (hz j)).1).div_const
      (d j)).aestronglyMeasurable.aemeasurable
  have hf := aemeasurable_of_tendsto_metrizable_ae atTop hm hq
  have hb : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, |q j ω|≤L := by
    filter_upwards [h G hG,h V hV] with j hg hv
    filter_upwards [hg,hv,(G j).ray,(V j).ray] with ω hg' hv' hr hu
    have he : |((V j).r ω-(G j).r ω)/d j| ≤ M*A :=
      (LY.bounded (hp j) (hd j) hr hu).trans (mul_le_mul_of_nonneg_right hg'.1 ha.le)
    exact QB.power_bound hn hu.1 hr.1 hv'.1 hg'.1 he
  have hb' : ∀ᵐ ω ∂σ n, |f ω|≤L := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hb
    have hu : ∀ᵐ ω ∂σ n, ∀ j, N≤j → |q j ω|≤L :=
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => hN j hj
    filter_upwards [hu,hq] with ω hj hω
    exact le_of_tendsto hω.abs ((eventually_ge_atTop N).mono hj)
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => L+L)
    (Eventually.of_forall fun j => ?_) ?_ (integrable_const _) ?_
  · exact (continuous_abs.measurable.comp_aemeasurable ((hm j).sub hf)).aestronglyMeasurable
  · filter_upwards [hb] with j hj
    filter_upwards [hj,hb'] with ω hj' hω
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hj' hω)
  filter_upwards [hq] with ω hω
  simpa only [sub_self,abs_zero] using (hω.sub_const (f ω)).abs

end Planar.IAC
