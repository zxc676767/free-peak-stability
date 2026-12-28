import OKDepth
import OKCloseV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι} {U Γ : ι → ℝ} {W : ι → E} {G : ι → E → ℝ}

theorem adjust_small (s : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), HB.adjust 2 s ε ≤ 4*Real.sqrt ε := by
  have ht := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.const_mul (1+2*s)
  rw [Real.sqrt_zero,mul_zero] at ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually
    (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)))] with ε h
  unfold HB.adjust
  norm_num
  rw [div_le_iff₀ (show 0<1-(1+2*s)*Real.sqrt ε by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h.le (Real.sqrt_nonneg ε)]

variable (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (h : ∀ᶠ i in l, 1≤U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (he : Tendsto (fun i => V.errorV s (G i)) l (𝓝[>] (0:ℝ)))

include hs hq hp h he

theorem corner_sufficient
    (hu : Tendsto U l (𝓝ˢ (interval F L c)))
    (hw : Tendsto (fun i => (W i 0+W i 1)/Real.sqrt (V.errorV s (G i))) l (𝓝 0)) :
    Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)) := by
  have hu' : ∀ᶠ i in l, 0<U i := h.mono fun i hi => zero_lt_one.trans_le hi.1
  have h₁ := (moving_iff hs hq hp hu' he).mpr hu
  have ht := h₁.sub (hw.const_mul 2)
  rw [mul_zero,sub_zero] at ht
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    filter_upwards [ht.eventually_const_lt hr,h,he.eventually self_mem_nhdsWithin,
      he.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))),
      hw.eventually (eventually_lt_nhds zero_lt_one)] with i hr h hx hy hw
    obtain ⟨hu,hγ,hpl⟩ := h
    have hz := Real.sqrt_pos.mpr (show 0<V.errorV s (G i) from hx)
    have hw' := (div_lt_one hz).mp hw
    have hw₀ := hw'.trans_le (Real.sqrt_le_one.mpr hy.le)
    refine hr.trans_le ?_
    dsimp only
    rw [ratio,hpl.identify hs (zero_lt_one.trans_le hu) hγ,← mul_div_assoc,← sub_div,scoreA]
    exact div_le_div_of_nonneg_right (hpl.close hs hu hγ le_rfl hw₀.le) hz.le
  intro r hr
  filter_upwards [he.eventually (trap_upper hs hq hp hr),h] with i hr h
  exact hr _ (h.2.2.trap (zero_lt_one.trans_le h.1) h.2.1) rfl

theorem long_necessary (ht : Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c))) :
    Tendsto U l (𝓝ˢ (interval F L c)) ∧ ∀ᶠ i in l, W i 0 ≤ 1/2 := by
  have h' := h.mono fun i hi => And.intro (zero_lt_one.trans_le hi.1) hi.2
  have ho := trap_necessary hs hq hp h' he ht
  have hv : ∀ᶠ i in l, 1<oriented (U i) (W i) :=
    ho.eventually (isOpen_Ioi.mem_nhdsSet.mpr (interval_gt hs hq hp))
  have hw : ∀ᶠ i in l, W i 0 ≤ 1/2 := by
    filter_upwards [h,hv] with i hi hv
    by_contra! hn
    rw [oriented,if_neg (not_le.mpr hn)] at hv
    exact (not_le.mpr hv) (inv_le_one_of_one_le₀ hi.1)
  exact ⟨ho.congr' (hw.mono fun i hi => if_pos hi),hw⟩

theorem long_depth (ht : Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)))
    (hr : 0<r) (h₀ : (1+2*s)/2<r/4 ∨ cutoff (ν s) (Z s)=(1+c)/2) :
    ∀ᶠ i in l, W i 0/Real.sqrt (V.errorV s (G i))<r := by
  have h' := h.mono fun i hi => And.intro (zero_lt_one.trans_le hi.1) hi.2
  have hd := depth_bound hs hq hp h' he ht (by positivity : 0<r/4) h₀
  filter_upwards [h,(long_necessary hs hq hp h he ht).2,hd,he.eventually (adjust_small s),
    he.eventually self_mem_nhdsWithin] with i h hw hd ha hx
  obtain ⟨hu,hγ,hpl⟩ := h
  have hu' := zero_lt_one.trans_le hu
  have hz := Real.sqrt_pos.mpr (show 0<V.errorV s (G i) from hx)
  rw [depth,min_eq_left (by linarith only [hw]),max_eq_left hu,
    ← hpl.identify hs hu' hγ,chooseγ] at hd
  rw [div_lt_iff₀ hz]
  apply lt_of_mul_lt_mul_right _ hu'.le
  have hv := vol_pos hu'
  have hs₁ : V₀ (U i)≤U i := by unfold V₀;linarith only [hu]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hv.le) hr.le
  linarith only [hd,hm,mul_le_mul_of_nonneg_right hs₁ (mul_pos hr hz).le]

theorem bottom_iff (hwide : F c/F (-c)<L (-c)/F c)
    (hb : ∀ᶠ i in l, W i 1=0) :
    Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)) ↔
    Tendsto U l (𝓝ˢ (interval F L c)) ∧
      Tendsto (fun i => W i 0/Real.sqrt (V.errorV s (G i))) l (𝓝 0) := by
  constructor
  · intro ht
    have hc := at_peak hs (left hs) hq hp
    have hp' := hp.2.1.trans_eq hc.2.1
    have hh := (div_lt_div_iff₀ (fit hs hq hc).2.1 hp').mp hwide
    have hm : F c<other F L c := by
      unfold other
      apply (Real.lt_sqrt hp'.le).mpr
      rw [sq,mul_comm (F (-c))]
      exact hh
    have hcut := threshold hs (left hs) hq hp hm
    refine ⟨(long_necessary hs hq hp h he ht).1,tendsto_order.2 ⟨?_,?_⟩⟩
    · intro r hr
      exact h.mono fun _ hi => hr.trans_le (div_nonneg hi.2.2.vertex.1.1 (Real.sqrt_nonneg _))
    intro r hr
    exact long_depth hs hq hp h he ht hr (Or.inr hcut)
  rintro ⟨hu,hw⟩
  refine corner_sufficient hs hq hp h he hu (hw.congr' ?_)
  filter_upwards [hb] with i hi
  simp [hi]


end Planar.OK
