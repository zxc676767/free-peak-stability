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

set_option maxHeartbeats 450000 in
/-- Strong first variation at moving base bodies. The correction is evaluated at
the moving normal, for direct use in the contact inequality. -/
theorem cut_power [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hz : ∀ j, 0∈interior (S j))
    (hh : ∀ j, PR.Solid (H j)) (hw : ∀ j, 0∈interior (H j))
    (hS : Near K S) (hH : Near K H) (hd : ∀ j, 0<d j) (ht : Tendsto d atTop (𝓝 0))
    (ha : 0<A) (hc : Continuous D) (hb : ∀ j, ∀ p∈bodyPolar (S j), |D p|≤A)
    (hp : ∀ j, LY.Perturb (chart (hs j) (hz j)) (chart (hh j) (hw j))
      A (d j) (fun p _ => D p)) :
    Tendsto (fun j => ∫ ω, |(power (H j) ω-power (S j) ω)/d j-
      (n:ℝ)*power K ω*field (S j) D ω| ∂σ n) atTop (𝓝 0) := by
  let J := prof hk hi
  let G := fun j => chart (hs j) (hz j)
  let V := fun j => chart (hh j) (hw j)
  have hJ : J.body=K := OP.center_id K
  have hG : LD.closeTo J G := by rw [LD.closeTo,hJ]; exact hS
  have hV : LD.closeTo J V := by rw [LD.closeTo,hJ]; exact hH
  have hl : ∀ᵐ ω ∂σ n, Tendsto (fun j => LY.diff G V d j ω) atTop
      (𝓝 (J.r ω*D (LD.normal J ω))) :=
    LY.pointwise hG hd ht hp (LY.fixed_trace J (f:=fun p _ => D p) (hc.comp continuous_fst))
  obtain ⟨M,hM,h⟩ := LD.profile_bound J
  obtain ⟨_,hj⟩ := (h (fun _ => J) (by simp [LD.closeTo])).exists
  let L := (n:ℝ)*M^(n-1)*(M*A)+(n:ℝ)*M^n*A
  rw [← integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
    (Eventually.of_forall fun j => ?_) ?_ (integrable_const L) ?_
  · have h₁ := ((power_mass hn (hh j) (hw j)).1.sub (power_mass hn (hs j) (hz j)).1).div_const (d j)
    have h₂ := (QC.rate_int hk hi (field_integrable (hs j) (hz j) hc (hb j)).1).const_mul (n:ℝ)
    simpa only [mul_assoc] using (h₁.sub h₂).abs.aestronglyMeasurable
  · filter_upwards [h G hG,h V hV] with j hg hv
    filter_upwards [hg,hv,hj,(G j).ray,(V j).ray,J.ray,field_bound (hs j) (hz j) (hb j)]
      with ω hg' hv' hj' hr hu h₀ hb'
    have he : |((V j).r ω-(G j).r ω)/d j| ≤ M*A :=
      (LY.bounded (hp j) (hd j) hr hu).trans (mul_le_mul_of_nonneg_right hg'.1 ha.le)
    rw [Real.norm_eq_abs,abs_abs,←QB.profile_power hk hi]
    refine (abs_sub _ _).trans (add_le_add
      (QB.power_bound hn hu.1 hr.1 hv'.1 hg'.1 he) ?_)
    rw [abs_mul,abs_of_pos (by exact mul_pos (by positivity : 0<(n:ℝ)) (pow_pos h₀.1 n))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀.1.le hj'.1 _) (by positivity)) hb' (abs_nonneg _) (by positivity)
  filter_upwards [hl,LD.close_radial hG,LD.close_radial hV,(hS.normals hk hs hi).1]
    with ω hω hg hv hf
  have h₁ := QB.power_tendsto hn hv hg hω
  have h₂ := ((hc.tendsto _).comp hf).const_mul ((n:ℝ)*power K ω)
  rw [nu,dif_pos (And.intro hk hi),←QB.profile_power hk hi] at h₂
  have h₃ := (h₁.sub h₂).abs
  change Tendsto _ _ (𝓝 |(n:ℝ)*J.r ω^n*D (LD.normal J ω)-(n:ℝ)*J.r ω^n*D (LD.normal J ω)|) at h₃
  rw [sub_self,abs_zero] at h₃
  rw [←QB.profile_power hk hi]
  exact h₃

end Planar.IAC
