import OKWallV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {K : Set ℝ}

def Good (s u γ r : ℝ) := ∀ v f, Placed s u γ v f → v 0≤1/2 → scoreA s f < r

theorem strict_jointV (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hout : u∉interval F L c) :
    ∃ r, r < sharp s F L c ∧ ∀ᶠ q in around u, Good s q.1 q.2 r := by
  rw [← inside_iff hs hq hp,Inside] at hout
  unfold sharp
  rw [(at_peak hs (left hs) hq hp).2.1]
  rcases lt_or_ge (u*F (-c)) (F c) with h|h
  · obtain ⟨a,b,d,ha,hb,hd,hbal,hlt⟩ := strictV hs hq hp hu h
    obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
      (show 0<(1+2*s)/2 by positivity))
    exact ⟨r,hr',upper_localV hs hu ha hb hd hbal hr⟩
  obtain ⟨b,d,e,hb,hd,he,hbal,hlt⟩ := large_price hs hq hp hu ((inv_mul_lt_iff₀ hu).mpr
    (lt_of_not_ge fun hh => hout ⟨h,hh⟩))
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt
    (show 0<(1+2*s)/2 by positivity))
  exact ⟨r,hr',(fold_local hs hu hb hd he hbal hr).mono fun _ h v f hpl _ => h v f hpl⟩

theorem joint_upperV (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hr : sharp s F L c < r) :
    ∀ᶠ q in around u, Good s q.1 q.2 r := by
  by_cases hx : u∈interval F L c
  · obtain ⟨a,b,d,ha,hb,hd,hbal,he⟩ := rangeV hs hq hp hu ((inside_iff hs hq hp).mpr hx)
    exact upper_localV hs hu ha hb hd hbal (by rw [he];exact hr)
  obtain ⟨r',hr',he⟩ := strict_jointV hs hq hp hu hx
  exact he.mono fun _ h v f hpl hv => (h v f hpl hv).trans (hr'.trans hr)

theorem tailsV (hs : 0<1+2*s) (hr : 0<r) :
    ∃ a>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, u∉Icc a a⁻¹ → Good s u (chooseγ s u ε) r := by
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
  intro u hu hn v f hpl hv
  have hg : edge u<a := lt_of_not_ge fun h => hn
    ⟨h.trans (min_le_left _ _),by
      have hz : a≤u⁻¹ := h.trans (min_le_right _ _)
      simpa using (inv_anti₀ ha hz)⟩
  have hp : P (edge u) := ha' (by rwa [Real.dist_eq,sub_zero,abs_of_pos (edge_pos hu)])
  have hb : 0<size s ε := half_pos hadj.2.1
  rw [← show (1+u)*size s ε = chooseγ s u ε by unfold size chooseγ V₀;ring] at hpl
  exact (hpl.edge_estimate hs hu hb hx.le hy.le).trans_lt (h hp hq)

theorem lift_compactV (hk : IsCompact K) (s r : ℝ)
    (h : ∀ u∈K, ∃ a, a<r ∧ ∀ᶠ q in around u, Good s q.1 (chooseγ s q.1 q.2) a) :
    ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u∈K, Good s u (chooseγ s u ε) a := by
  refine hk.induction_on (p:=fun S => ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ u∈S, Good s u (chooseγ s u ε) a) ?_ ?_ ?_ ?_
  · exact ⟨r-1,by linarith,Eventually.of_forall (by simp)⟩
  · intro A B hsub hB
    obtain ⟨a,ha,he⟩ := hB
    exact ⟨a,ha,he.mono fun _ hh u hu => hh u (hsub hu)⟩
  · rintro A B ⟨a,ha,he⟩ ⟨b,hb,hf⟩
    refine ⟨max a b,max_lt ha hb,?_⟩
    filter_upwards [he,hf] with ε h₁ h₂
    rintro u (hu|hu) v f hpl hv
    · exact lt_max_of_lt_left (h₁ u hu v f hpl hv)
    exact lt_max_of_lt_right (h₂ u hu v f hpl hv)
  intro u hu
  obtain ⟨a,ha,he⟩ := h u hu
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp he
  exact ⟨{v|P v},mem_nhdsWithin_of_mem_nhds hP,a,ha,hQ.mono fun _ hε _ hv => hPQ hv hε⟩

theorem lift_closedV (hs : 0<1+2*s) (hr : 0<r) (hk : IsClosed K)
    (h : ∀ u∈K, 0<u → ∃ a, a<r ∧ ∀ᶠ q in around u, Good s q.1 q.2 a) :
    ∃ a, a<r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u∈K, 0<u → Good s u (chooseγ s u ε) a := by
  obtain ⟨t,ht,he⟩ := tailsV hs (half_pos hr)
  have hh : IsCompact (Icc t t⁻¹ ∩ K) := isCompact_Icc.inter_right hk
  obtain ⟨a,ha,hf⟩ := lift_compactV hh s r (fun u hu => by
    have hp := ht.trans_le hu.1.1
    obtain ⟨a,ha,hx⟩ := h u hu.2 hp
    exact ⟨a,ha,(choose_joint hs hp).eventually hx⟩)
  refine ⟨max (r/2) a,max_lt (half_lt_self hr) ha,?_⟩
  filter_upwards [he,hf] with ε he hf
  intro u hK hu v f hpl hv
  by_cases ht : u∈Icc t t⁻¹
  · exact lt_max_of_lt_right (hf u ⟨ht,hK⟩ v f hpl hv)
  exact lt_max_of_lt_left (he u hu ht v f hpl hv)

theorem uniform_upperV (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, Good s u (chooseγ s u ε) r := by
  obtain ⟨a,ha,hb⟩ := exists_between hr
  obtain ⟨b,hle,he⟩ := lift_closedV hs ((positive hs hp).trans hr) isClosed_univ
    (fun _ _ hu => ⟨a,hb,joint_upperV hs hq hp hu ha⟩)
  exact he.mono fun _ hh u hu v f hpl hv => (hh u (mem_univ _) hu v f hpl hv).trans hle

theorem uniform_gapV (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hk : IsOpen K) (hi : interval F L c ⊆ K) :
    ∃ r, r<sharp s F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u>0, u∉K → Good s u (chooseγ s u ε) r := by
  obtain ⟨r,hr,he⟩ := lift_closedV hs (positive hs hp) hk.isClosed_compl
    (fun u hu h => strict_jointV hs hq hp h (fun hx => hu (hi hx)))
  exact ⟨r,hr,he.mono fun _ hh u hu h => hh u h hu⟩

end Planar.OK
