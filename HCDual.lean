import HCPair

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R α B G : Ω → ℝ}

/-- The inputs in the smooth, volume-one normalization of HPCompact,
Section 3. On the normal sphere μ=h dS/n is the centered cone probability,
B is the perturbed support divided by h, and R is the mixed-area ratio.
The trace and mixed-volume inequalities are explicit hypotheses. -/
structure Inverse (μ : Measure Ω) (d : ℕ) (t T z : ℝ) (α B R : Ω → ℝ) : Prop where
  hd : 1 ≤ d
  ha : Integrable α μ
  hc : (∫ y, α y ∂μ) = 0
  ht : ∀ᵐ y ∂μ, |α y| ≤ T
  hs : |t| * T ≤ 1/2
  hB : Integrable B μ
  hp : ∀ᵐ y ∂μ, 0 ≤ B y
  hR : Integrable R μ
  hn : ∀ᵐ y ∂μ, 0 < R y
  hdet : ∀ᵐ y ∂μ, 1+t*α y ≤ R y ^ d
  hm : (∫ y, B y ∂μ) = ∫ y, R y ∂μ
  hb : 1/2 ≤ volume μ B α t
  hb' : volume μ B α t ≤ 1
  hmix : volume μ B α t ≤ (∫ y, R y ∂μ)^2
  hz : volume μ B α t ^ 2 ≤ z
  trace : (∫ y, α y * B y ∂μ)^2 ≤ T^2*((∫ y, R y ∂μ)^2-z)

theorem dual_estimate (h : Inverse μ d t T z α B R) :
    |(∫ y, R y ∂μ)-1| ≤ 6*T^2*t^2 ∧
    (∫ y, R y ∂μ)^2-z ≤ 9*T^2*t^2 ∧
    (∫ y, |R y-1-(t/d)*α y| ∂μ) ≤ 10*T^2*t^2 ∧
    ∀ {G : Ω → ℝ} {H : ℝ}, Integrable G μ → (∀ᵐ y ∂μ, |G y| ≤ H) → 0 ≤ H →
      |t*(∫ y, G y * α y ∂μ) + d * pairing μ G R| ≤ 16*d*H*T^2*t^2 := by
  obtain ⟨hm,hz⟩ := cone_bound h.ha h.hB h.hp h.ht h.hs h.hm h.hb h.hb' h.hmix h.hz h.trace
  have hw := residual_bound h.hd h.ha h.hR h.hc h.hn h.hdet h.ht h.hs hm
  exact ⟨hm,hz,hw,fun {_ _} hG hu hH => pair_bound h.hd h.ha h.hR hG hu hH hm hw⟩

theorem derivative (h : Inverse μ d t T z α B R) (ht : 0<t)
    (hG : Integrable G μ) (hu : ∀ᵐ y ∂μ, |G y| ≤ H) (hH : 0 ≤ H) :
    |(∫ y, G y * α y ∂μ)+d*(pairing μ G R/t)| ≤ 16*d*H*T^2*t := by
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,mul_add,mul_left_comm t (d:ℝ),
    mul_div_cancel₀ _ ht.ne']
  linarith only [(dual_estimate h).2.2.2 hG hu hH]

theorem weak_dual {Z : ℝ → ℝ} {P F : ℝ → Ω → ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, Inverse μ d t T (Z t) α (P t) (F t))
    (hG : Integrable G μ) (hu : ∀ᵐ y ∂μ, |G y| ≤ H) (hH : 0 ≤ H) :
    Tendsto (fun t => -(d:ℝ)*(pairing μ G (F t)/t)) (𝓝[>] 0)
      (𝓝 (∫ y, G y * α y ∂μ)) := by
  have ht : Tendsto (fun t : ℝ => 16*d*H*T^2*t) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h₀.const_mul (16*d*H*T^2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)] with t h' ht' hi
  rw [Real.dist_eq,abs_sub_comm,neg_mul,sub_neg_eq_add]
  exact lt_of_le_of_lt (derivative h' ht' hG hu hH) hi

end Planar.HC

