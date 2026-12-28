import OKLower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}
variable {ι : Type*} {l : Filter ι} {U ε : ι → ℝ}

theorem uniform_lower (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : r<sharp s F L c) :
    ∀ᶠ q in (𝓝ˢ (interval F L c)) ×ˢ 𝓝[>] (0:ℝ), r<ratio s q.1 q.2 := by
  refine (show IsCompact (interval F L c) from isCompact_Icc).mem_nhdsSet_prod_of_forall ?_
  intro u hu
  have h := fit hs hq (at_peak hs (left hs) hq hp)
  have hv : 0<u := (div_pos (hp.2.1.trans_eq (at_peak hs (left hs) hq hp).2.1)
    h.2.1).trans_le hu.1
  exact joint_lower hs hq hp hv hu hr

/-- Arbitrary moving aspect ratios. No boundedness, rate, or convergence
assumption on the aspects is imposed. -/
theorem moving_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : ∀ᶠ i in l, 0<U i) (he : Tendsto ε l (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => ratio s (U i) (ε i)) l (𝓝 (sharp s F L c)) ↔
      Tendsto U l (𝓝ˢ (Icc (F c/F (-c)) (L (-c)/F c))) := by
  change _ ↔ Tendsto U l (𝓝ˢ (interval F L c))
  constructor
  · intro ht
    refine (hasBasis_nhdsSet _).tendsto_right_iff.mpr ?_
    rintro K ⟨hk,hi⟩
    obtain ⟨r,hr,hg⟩ := uniform_gap hs hq hp hk hi
    filter_upwards [he.eventually hg,ht.eventually_const_lt hr,hu] with i hg hr hu
    exact Classical.byContradiction fun hn => lt_asymm hr (hg _ hu hn)
  intro ht
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    exact (ht.prodMk he).eventually (uniform_lower hs hq hp hr)
  intro r hr
  filter_upwards [he.eventually (uniform_upper hs hq hp hr),hu] with i h h'
  exact h _ h'

def best (s ε : ℝ) := sSup ((fun u => ratio s u ε) '' Ioi (0:ℝ))

theorem best_limit (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    Tendsto (best s) (𝓝[>] 0) (𝓝 (sharp s F L c)) := by
  let u := aspect F L c
  have hu : 0<u := (fit hs hq (at_peak hs (left hs) hq hp)).1
  have h₀ := (optimal_law hs hq hp).2
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    filter_upwards [h₀.eventually_const_lt hr,uniform_upper hs hq hp
      (lt_add_one (sharp s F L c))] with ε he hu'
    exact lt_of_lt_of_le he (le_csSup (show BddAbove ((fun u => ratio s u ε) '' Ioi 0) from
      ⟨_,by rintro _ ⟨v,hv,rfl⟩; exact (hu' v hv).le⟩) ⟨u,hu,rfl⟩)
  intro r hr
  obtain ⟨a,ha,ha'⟩ := exists_between hr
  filter_upwards [uniform_upper hs hq hp ha] with ε he
  refine lt_of_le_of_lt (csSup_le ⟨_,u,hu,rfl⟩ ?_) ha'
  rintro _ ⟨v,hv,rfl⟩
  exact (he v hv).le

end Planar.OK
