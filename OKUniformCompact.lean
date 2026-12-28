import OKEdge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ} {K : Set ℝ}
def size (s ε : ℝ) := HB.adjust 2 s ε / 2

theorem tails (hs : 0<1+2*s) (hr : 0<r) :
    ∃ a>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, u∉Icc a a⁻¹ → ratio s u ε < r := by
  have hc : Continuous (fun q : ℝ×ℝ => bound s q.1 q.2) := by unfold bound;fun_prop
  have h0 : bound s 0 0 < r := by simpa [bound] using hr
  have he : ∀ᶠ q in 𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ), bound s q.1 q.2 < r := by
    rw [← nhds_prod_eq]
    exact (hc.tendsto (0,0)).eventually (eventually_lt_nhds h0)
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp he
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hP
  have h₁ := HB.adjust_limit (by decide) (adm hs)
  have h₂ : Tendsto (size s) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa only [size,zero_div] using (h₁.mono_right nhdsWithin_le_nhds).div_const 2
  have h₃ := h₂.const_mul 2
  rw [mul_zero] at h₃
  refine ⟨a,ha,?_⟩
  filter_upwards [h₂.eventually hQ,h₃.eventually (eventually_lt_nhds
      (show (0:ℝ)<1/4 by norm_num)),(h₃.const_mul |s|).eventually
      (eventually_lt_nhds (show |s| * (0:ℝ) < 1/2 by norm_num)),
      HB.adjust_ready (by decide) (adm hs)] with ε hq hx hy hadj
  intro u hu hn
  have hg : edge u<a := lt_of_not_ge fun h => hn
    ⟨h.trans (min_le_left _ _),by
      have hz : a≤u⁻¹ := h.trans (min_le_right _ _)
      simpa using (inv_anti₀ ha hz)⟩
  have hp : P (edge u) := ha' (by rwa [Real.dist_eq,sub_zero,abs_of_pos (edge_pos hu)])
  have hb : 0<size s ε := half_pos hadj.2.1
  have hz := (edge_estimate hs hu hb hx.le hy.le).trans_lt (h hp hq)
  rw [show (1+u)*size s ε = chooseγ s u ε by unfold size chooseγ V₀;ring,
    direct,gap,LB.exact_gap hs hu (show 0≤chooseγ s u ε from (mul_pos (vol_pos hu) hadj.2.1).le)] at hz
  have hm := hadj.2.2.2
  norm_num at hm
  unfold ratio chooseγ
  unfold chooseγ at hz
  rwa [mul_div_cancel_left₀ _ (vol_pos hu).ne',hm] at hz

theorem lift_compact (hk : IsCompact K) (s r : ℝ)
    (h : ∀ u∈K, ∃ a, a<r ∧ ∀ᶠ q in around u, ratio s q.1 q.2 < a) :
    ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u∈K, ratio s u ε < a := by
  refine hk.induction_on (p:=fun S => ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ u∈S, ratio s u ε < a) ?_ ?_ ?_ ?_
  · exact ⟨r-1,by linarith,Eventually.of_forall (by simp)⟩
  · intro A B hsub hB
    obtain ⟨a,ha,he⟩ := hB
    exact ⟨a,ha,he.mono fun _ hh u hu => hh u (hsub hu)⟩
  · rintro A B ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    refine ⟨max a b,max_lt ha hb,?_⟩
    filter_upwards [he,hf] with ε h₁ h₂
    rintro u (hu|hu)
    · exact lt_max_of_lt_left (h₁ u hu)
    exact lt_max_of_lt_right (h₂ u hu)
  intro u hu
  obtain ⟨a,ha,he⟩ := h u hu
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp he
  exact ⟨{v|P v},mem_nhdsWithin_of_mem_nhds hP,a,ha,hQ.mono fun _ hε _ hv => hPQ hv hε⟩

end Planar.OK
