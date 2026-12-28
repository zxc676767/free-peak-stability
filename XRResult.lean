import XRCombined
import XRUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

/-- Uniform all-height lower bound for an arbitrary anchored, vertically
compressed body satisfying the endpoint conditions. There is no regularity
assumption on the upper graph beyond the hypotheses of KG.Profile. -/
theorem global_bound (hs : 0<1+2*s) (hq : LB.QData s U V) (ha : LX.Peak U V c)
    (h : Anchored S) (hl : 2*U c ≤ (U c+V (-c))*S.width*S.hi 0)
    (hr : 2*U c ≤ (U c+U (-c))*S.width*S.hi 1) :
    GlobalBound s c A (S.width*U c) := by
  obtain ⟨hp,h₀,h₁,hprices⟩ := prices hs hq ha hl hr
  obtain ⟨_,hu⟩ := hq.1
  obtain ⟨m,hm⟩ := shadow hs hu (Ioo_subset_Icc_self ha.1)
  intro B hB b hb
  let D := margin S B
  have hD : 0<D := by
    have hw := S.pos
    unfold D margin
    positivity
  obtain ⟨δ,L,H,hb'⟩ := choose S h₀ h₁ D hb
  have hd : Tendsto (drift S D s) (𝓝[>] 0) (𝓝 0) := by
    simpa [drift] using ((show Continuous (drift S D s) by unfold drift; fun_prop).tendsto
      0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ht := (tendsto_const_nhds (x:=S.width*U c-δ*reserve S (U c) D) |>.sub
    ((err_limit D (Patch.scale D L) L s).const_mul (S.hi 0+S.hi 1))).sub hd
  rw [mul_zero,sub_zero,sub_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually_const_lt hb',
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with γ hg hγ hγ'
  intro η z F hη hz hz' hF hzero hi
  have M := control S hB hη hz hz'
  have htax : 0≤tax s D L γ := by
    have hL := H.pos
    have hj := J1_pos hs
    unfold tax err Patch.scale
    positivity
  refine hγ.le.trans ((sub_le_sub (edge_bound H M hp htax) le_rfl).trans ?_)
  exact total h H M hF hzero hs hg (show γ<1 from hγ').le ha.1 hm hD hprices hi

end Planar.XR
