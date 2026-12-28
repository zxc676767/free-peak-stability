import BEKBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEK
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

variable {q z : Space (m+2)} {d : ℕ → ℝ}

/-- Positions attaining the optimal marked model on a fixed limiting trace. -/
def positions (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) :=
  {q ∈ K | IGH.model s K F q = BDP.C m s}

theorem model_le_iff (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) :
    IGH.model s K F p ≤ IGH.model s K F q ↔ IGM.peak s K F p ≤ IGM.peak s K F q := by
  have hv : 0<2*volume.real K := by rw [ha.unit]; norm_num
  rw [IGH.model,IGH.model,div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr he),
    div_le_div_iff_of_pos_right hv]

theorem model_eq_iff (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) :
    IGH.model s K F p = IGH.model s K F q ↔ IGM.peak s K F p = IGM.peak s K F q := by
  rw [le_antisymm_iff,model_le_iff ha he,model_le_iff ha he,←le_antisymm_iff]

theorem compact (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) :
    IsCompact (positions s K F) := by
  obtain ⟨_,_,_,ho⟩ := IGH.motion ha hs
  let b := BDP.C m s*Real.sqrt (OR.relaxed K F)*(2*volume.real K)
  have hv : 0<2*volume.real K := by rw [ha.unit]; norm_num
  have ht : positions s K F = K ∩ (IGM.peak s K F ⁻¹' Ici b) := by
    ext q
    simp only [positions,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ici]
    refine and_congr_right fun hq => ?_
    rw [le_antisymm_iff,and_iff_right (hm ha hq he),IGH.model,
      le_div_iff₀ (Real.sqrt_pos.mpr he),le_div_iff₀ hv]
  rw [ht]
  exact ha.body.compact.inter_right ((IGM.upper ho (by omega) hs).isClosed_preimage b)

theorem upward (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) (hp : p∈positions s K F)
    (hq : q∈K) (hc : ICW.contact K p ⊆ ICW.contact K q) : q∈positions s K F := by
  obtain ⟨_,_,_,ho⟩ := IGH.motion ha hs
  exact ⟨hq,le_antisymm (hm ha hq he) (hp.2.symm.trans_le
    ((model_le_iff ha he).mpr (IGM.dominates ho (by omega) hs hc)))⟩

/-- Optimal positions form an extreme subset, which need not be convex. -/
theorem extreme (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) :
    IsExtreme ℝ K (positions s K F) := by
  refine ⟨fun _ hp => hp.1,?_⟩
  intro x hx y hy p hp hxy
  have hc := ICW.contact_segment hx hy hxy
  exact ⟨upward hs hm ha he hp hx (hc ▸ inter_subset_left),
    upward hs hm ha he hp hy (hc ▸ inter_subset_right)⟩

theorem Frame.positions (hw : Frame s u v P K F p Q)
    (hz : Saturated s u v P K F p Q)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s) :
    p∈positions s K F ∧ IsCompact (positions s K F) ∧ IsExtreme ℝ K (positions s K F) ∧
      ∃ q ∈ K.extremePoints ℝ, q∈positions s K F ∧ ICW.contact K p ⊆ ICW.contact K q := by
  obtain ⟨A,B,H,ha⟩ := hw.aligned
  have hp : p∈BEK.positions s K F := ⟨hw.point,hz.2.1⟩
  obtain ⟨q,hq,hc⟩ := ICW.extreme_contact ha.body.compact hw.point
  exact ⟨hp,compact hs hm ha hz.1,extreme hs hm ha hz.1,
    q,hq,upward hs hm ha hz.1 hp hq.1 hc,hc⟩

end Planar.BEK
