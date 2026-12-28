import OKRescale
import OKShapeV


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {ι : Type*} {l : Filter ι} {U Γ : ι → ℝ} {W : ι → E} {G : ι → E → ℝ}

/-- The normalized horizontal distance to the nearer vertical side, in
units of the added side length in the opposite orientation. -/
def depth (u : ℝ) (v : E) := min (v 0) (1-v 0)*max u 1

theorem depth_nn (hv : v∈LB.slice u 0 1) : 0≤depth u v :=
  mul_nonneg (le_min hv.1.1 (sub_nonneg.mpr hv.1.2)) (zero_le_one.trans (le_max_right _ _))

theorem Placed.opposite (hpl : Placed s u γ v f) (hs : 0<1+2*s) (hu : 0<u) (hg : 0≤γ)
    (ho : 1<oriented u v) (hk : γ*k ≤ depth u v) :
    ∃ z∈Iic (1:ℝ), 0<z ∧ ∃ w g, Placed s z (chooseγ s z (V.errorV s f)) w g ∧
      chooseγ s z (V.errorV s f)*k≤1-w 0 ∧ scoreA s g=scoreA s f := by
  unfold depth at hk
  unfold oriented at ho
  split_ifs at ho with h
  · rw [max_eq_left ho.le,min_eq_left (by linarith only [h])] at hk
    refine ⟨u⁻¹,inv_le_one_of_one_le₀ ho.le,inv_pos.mpr hu,reflectV u v,_,?_,?_,score_affine hs (turn hu) 0 hpl.law⟩
    · rw [← choose_inv hu,hpl.identify hs hu hg]
      exact hpl.reflect hu
    rw [← choose_inv hu,hpl.identify hs hu hg,div_mul_eq_mul_div,div_le_iff₀ hu]
    simpa [reflectV] using hk
  have hu' : u≤1 := le_of_not_gt fun hh => (not_le.mpr ho) (inv_le_one_of_one_le₀ hh.le)
  rw [max_eq_right hu',mul_one,min_eq_right (by linarith only [h])] at hk
  refine ⟨u,hu',hu,v,f,?_,?_,rfl⟩ <;> rw [hpl.identify hs hu hg]
  · exact hpl
  exact hk

variable (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (h : ∀ᶠ i in l, 0<U i ∧ 0≤Γ i ∧ Placed s (U i) (Γ i) (W i) (G i))
    (he : Tendsto (fun i => V.errorV s (G i)) l (𝓝[>] (0:ℝ)))
    (ht : Tendsto (fun i => scoreA s (G i)) l (𝓝 (sharp s F L c)))
include hs hq hp h he ht

theorem depth_bound (hk : 0<k) (h₀ : (1+2*s)/2<k ∨ cutoff (ν s) (Z s)=(1+c)/2) :
    ∀ᶠ i in l, depth (U i) (W i) < Γ i * k := by
  obtain ⟨r,hr,hg⟩ := gap_left hs hq hp hk h₀
  have h₁ := trap_necessary hs hq hp h he ht
  have h₂ : ∀ᶠ i in l, 1<oriented (U i) (W i) :=
    h₁.eventually (isOpen_Ioi.mem_nhdsSet.mpr (interval_gt hs hq hp))
  filter_upwards [h,h₂,he.eventually hg,ht.eventually_const_lt hr] with i h ho hg hr
  obtain ⟨hu,hγ,hpl⟩ := h
  by_contra! hn
  obtain ⟨z,hz,hz',w,g,hw,hg',hscore⟩ := hpl.opposite hs hu hγ ho hn
  exact lt_asymm hr (hscore.symm.trans_lt (hg _ hz hz' _ _ hw hg'))

theorem depth_small (hwide : F c/F (-c)<L (-c)/F c) :
    Tendsto (fun i => depth (U i) (W i)/Γ i) l (𝓝 0) := by
  have hc := at_peak hs (left hs) hq hp
  have hp' := hp.2.1.trans_eq hc.2.1
  have hh := (div_lt_div_iff₀ (fit hs hq hc).2.1 hp').mp hwide
  have hm : F c<other F L c := by
    unfold other
    apply (Real.lt_sqrt hp'.le).mpr
    rw [sq,mul_comm (F (-c))]
    exact hh
  have hcut := threshold hs (left hs) hq hp hm
  have hz : ∀ᶠ i in l, 0≤depth (U i) (W i) ∧ 0<Γ i := by
    filter_upwards [h,depth_bound hs hq hp h he ht zero_lt_one (Or.inr hcut)] with i h hx
    rw [mul_one] at hx
    have hn := depth_nn h.2.2.vertex
    exact ⟨hn,hn.trans_lt hx⟩
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    exact hz.mono fun _ h => hr.trans_le (div_nonneg h.1 h.2.le)
  intro r hr
  filter_upwards [hz,depth_bound hs hq hp h he ht hr (Or.inr hcut)] with i h hx
  rw [div_lt_iff₀ h.2,mul_comm]
  exact hx

end Planar.OK
