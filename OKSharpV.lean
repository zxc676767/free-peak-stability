import OKBottom
import OKPress


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι} {U Γ : ι → ℝ} {W : ι → E} {G : ι → E → ℝ}

theorem Placed.close_any (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 1≤u) (hg : 0≤γ) :
    FP.dist s (lawFn s u γ) - 2*v 0 ≤ FP.dist s f := by
  obtain ⟨p,hp,h⟩ := hpl.press hs (zero_lt_one.trans_le hu) hg
  exact (hp.close hs hu hg (d:=v 0) (by simp) hpl.vertex.1.2).trans h

variable (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (h : ∀ᶠ i in l, 1≤U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (he : Tendsto (fun i => V.errorV s (G i)) l (𝓝[>] (0:ℝ)))

include hs hq hp h he

theorem vertex_sufficient
    (hu : Tendsto U l (𝓝ˢ (interval F L c)))
    (hw : Tendsto (fun i => W i 0/Real.sqrt (V.errorV s (G i))) l (𝓝 0)) :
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
    refine hr.trans_le ?_
    dsimp only
    rw [ratio,hpl.identify hs (zero_lt_one.trans_le hu) hγ,← mul_div_assoc,← sub_div,scoreA]
    exact div_le_div_of_nonneg_right (hpl.close_any hs hu hγ) hz.le
  intro r hr
  filter_upwards [he.eventually (trap_upper hs hq hp hr),h] with i hr h
  exact hr _ (h.2.2.trap (zero_lt_one.trans_le h.1) h.2.1) rfl


theorem vertex_moving_iff (hwide : F c/F (-c)<L (-c)/F c) :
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
  exact vertex_sufficient hs hq hp h he hu hw


theorem vertex_necessary (ht : Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c))) :
    Tendsto U l (𝓝ˢ (interval F L c)) ∧ Tendsto (fun i => W i 0) l (𝓝 0) := by
  have hr : 0<4*(1+2*s) := by positivity
  have hw := long_depth hs hq hp h he ht hr (Or.inl (by linarith only [hs]))
  have hh := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp
    (he.mono_right nhdsWithin_le_nhds)
  have hx := hh.const_mul (4*(1+2*s))
  rw [Real.sqrt_zero,mul_zero] at hx
  refine ⟨(long_necessary hs hq hp h he ht).1,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
  · exact h.mono fun i hi => hi.2.2.vertex.1.1
  filter_upwards [hw,he.eventually self_mem_nhdsWithin] with i hw hi
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (show 0<V.errorV s (G i) from hi))).mp hw).le

omit h in
theorem vertex_fixed_iff (hu : 1≤u) [l.NeBot]
    (hf : ∀ᶠ i in l, 0≤Γ i ∧ Placed s u (Γ i) v (G i)) :
    Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)) ↔ u∈interval F L c ∧ v 0=0 := by
  have hm := hf.mono fun i hi => And.intro hu hi
  constructor
  · intro ht
    obtain ⟨hx,hy⟩ := vertex_necessary (U:=fun _ => u) (W:=fun _ => v) hs hq hp hm he ht
    have hmem : u∈interval F L c := by
      by_contra hn
      have hc : IsClosed (interval F L c) := isClosed_Icc
      have hv := hx.eventually (isClosed_singleton.isOpen_compl.mem_nhdsSet.mpr
        (show interval F L c ⊆ ({u} : Set ℝ)ᶜ from by
          intro w hw h';rw [show w=u from h'] at hw;exact hn hw))
      exact hv.exists.choose_spec rfl
    exact ⟨hmem,tendsto_nhds_unique tendsto_const_nhds hy⟩
  rintro ⟨hx,hy⟩
  refine vertex_sufficient (U:=fun _ => u) (W:=fun _ => v) hs hq hp hm he ?_ ?_
  · exact tendsto_const_nhds.mono_right (nhds_le_nhdsSet hx)
  simp [hy]

end Planar.OK
