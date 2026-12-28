import YKCore
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YK
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {A B K : Set (Space n)} {x : Space n} {β k₀ δ ε M : ℝ}
  {S H J : ℕ → Set (Space n)} {d k : ℕ → ℝ} {Z : ℕ → Space n}
  {F G : Dir n → ℝ} {ω : Dir n} {p : Dual n}

theorem excess_mass (hn : 0<n)
    (ha : PR.Solid A) (hz : 0∈interior A) (hb : PR.Solid B) (hw : 0∈interior B) (δ : ℝ) :
    Integrable (excess A B δ) (σ n) ∧
    (∫ ω, excess A B δ ω ∂σ n) =
      (n:ℝ)*(volume.real (upper A B \ (A∪B))/δ) := by
  obtain ⟨hc,h₀⟩ := common ha hz hb hw
  have hu := solid ha hb
  obtain ⟨ha₁,ha₂⟩ := power_mass hn ha hz
  obtain ⟨hb₁,hb₂⟩ := power_mass hn hb hw
  obtain ⟨hc₁,hc₂⟩ := power_mass hn hc h₀
  obtain ⟨hu₁,hu₂⟩ := power_mass hn hu (interior_mono (left A B) hz)
  have he : excess A B δ = fun ω =>
      (power (upper A B) ω-((power A ω+power B ω)-power (A∩B) ω))/δ := by
    funext ω
    rw [excess,power_meet ha hz hb hw]
    rcases le_total (power A ω) (power B ω) with h|h
    · rw [max_eq_right h,min_eq_left h,add_sub_cancel_left]
    rw [max_eq_left h,min_eq_right h,add_sub_cancel_right]
  rw [he]
  have hi : Integrable (fun ω => (power A ω+power B ω)-power (A∩B) ω) (σ n) :=
    (ha₁.add hb₁).sub hc₁
  have hi' : Integrable (fun ω => power A ω+power B ω) (σ n) := ha₁.add hb₁
  refine ⟨(hu₁.sub hi).div_const _,?_⟩
  have hv := measureReal_union_add_inter (μ:=volume) hb.compact.measurableSet
    ha.compact.measure_lt_top.ne hb.compact.measure_lt_top.ne
  rw [integral_div,integral_sub hu₁ hi,integral_sub hi' hc₁,integral_add ha₁ hb₁,
    hu₂,ha₂,hb₂,hc₂,measureReal_diff (union_subset (left A B) (right A B))
      (ha.compact.union hb.compact).measurableSet hu.compact.measure_lt_top.ne,←mul_div_assoc]
  congr 1
  linear_combination (n:ℝ)*hv

theorem excess_int [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (ha : PR.Solid A) (hz : 0∈interior A) (hb : PR.Solid B) (hw : 0∈interior B)
    (hd : 0<δ) (he : 0<ε) (hc : Controlled A (upper A B) K M ε) (hf : MemLp F 2 (σ n)) :
    (∫ ω, excess A B δ ω ∂σ n) ≤
    (∫ ω, |(power A ω-power B ω)/δ-(n:ℝ)*power K ω*F ω| ∂σ n) +
      (ε*(∫ ω, (1+|F ω|)^2 ∂σ n)+M^2/ε*error 2 A B A 0 δ F) := by
  have h₀ := OR.integrable_loss hb ha ha hz (good_two hf) δ
  have h₁ : Integrable (fun ω => |(power A ω-power B ω)/δ-(n:ℝ)*power K ω*F ω|) (σ n) := by
    have ht := ((power_mass hn ha hz).1.sub (power_mass hn hb hw).1).div_const δ
    simpa only [mul_assoc] using (ht.sub ((QC.rate_int hk hi hf).const_mul (n:ℝ))).abs
  have h₂ := ((good_two hf).2 1).const_mul ε
  have h₃ := h₀.const_mul (M^2/ε)
  have h₂₃ : Integrable (fun ω => ε*(1+|F ω|)^2 + M^2/ε*OQ.loss 2 A B A 0 δ F ω) (σ n) := h₂.add h₃
  rw [error,←integral_const_mul,←integral_const_mul,←integral_add h₂ h₃,←integral_add h₁ h₂₃]
  refine integral_mono_ae (excess_mass hn ha hz hb hw δ).1 (h₁.add (h₂.add h₃)) ?_
  filter_upwards [sphere_touch ha hz] with ω hω
  exact compare ha hz hb hd he hc hω F

set_option maxHeartbeats 300000 in
theorem excess_limit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (J j))
    (hS : Near K S) (hJ : Near K J) (hd : ∀ j, 0<d j) (hf : MemLp F 2 (σ n))
    (ht : Tendsto (fun j => error 2 (S j) (J j) (S j) 0 (d j) F) atTop (𝓝 0))
    (hr : Tendsto (fun j => ∫ ω, |(power (S j) ω-power (J j) ω)/d j-
        (n:ℝ)*power K ω*F ω| ∂σ n) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, excess (S j) (J j) (d j) ω ∂σ n) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := controlled hn hk hi hs (fun j => solid (hs j) (hh j)) hS
    (near_upper hk hs hh hS hJ)
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let A := ∫ ω, (1+|F ω|)^2 ∂σ n
  have hc : Continuous (fun ε : ℝ => ε*A) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*A<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := hr.add ((ht.const_mul (M^2/ε)).const_add (ε*A))
  rw [mul_zero,add_zero,zero_add] at h₂
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  obtain ⟨_,_,hjj⟩ := PC.inner hk hi hh hJ
  filter_upwards [hss,hjj,hM ε hε,
    h₂.eventually_lt_const hε'] with j ha hb hc' htj
  have hj := ha.1
  have hj' := hb.1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (positive (hs j) hj (hh j) hj' (hd j)))]
  exact (excess_int hn hk hi (hs j) hj (hh j) hj' (hd j) hε hc'.1 hf).trans_lt htj

end Planar.YK
