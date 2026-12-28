import LPContact
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A Y) {x y : ℝ}

def chord (x : ℝ) := (P.r-x)/(P.r-P.l)*P.F P.l+(x-P.l)/(P.r-P.l)*P.F P.r

theorem chord_le (h : P.l<P.r) (hx : x∈Icc P.l P.r) : chord P x ≤ P.F x := by
  have hp := sub_pos.mpr h
  have ha := div_nonneg (sub_nonneg.mpr hx.2) hp.le
  have hb := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have he : (P.r-x)/(P.r-P.l) + (x-P.l)/(P.r-P.l)=1 := by field_simp
  have hf : (P.r-x)/(P.r-P.l)*P.l + (x-P.l)/(P.r-P.l)*P.r=x := by field_simp;ring
  simpa only [smul_eq_mul,hf,chord] using P.concave.2
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) ha hb he

theorem cont : ContinuousOn P.F (Icc P.l P.r) := by
  rcases P.lr.eq_or_lt with hl|hl
  · rw [hl,Icc_self]
    exact continuousOn_singleton _ _
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hi : x∈interior (Icc P.l P.r)
    · have h := P.concave.neg.continuousOn_interior.continuousAt
        (isOpen_interior.mem_nhds hi)
      exact ((h.neg.continuousWithinAt (s:=Icc P.l P.r)).tendsto.eventually_const_lt
        (by simpa using ha)).mono (fun z hz => by simpa using hz)
    have he : chord P x = P.F x := by
      rw [interior_Icc] at hi
      rcases hx.1.eq_or_lt with h|h
      · rw [← h]
        simp [chord,(sub_pos.mpr hl).ne']
      have h' := hx.2.eq_or_lt.resolve_right (fun h' => hi ⟨h,h'⟩)
      rw [h']
      simp [chord,(sub_pos.mpr hl).ne']
    have hc : Continuous (chord P) := by unfold chord;fun_prop
    filter_upwards [self_mem_nhdsWithin,hc.continuousWithinAt.tendsto.eventually_const_lt
      (ha.trans_eq he.symm)] with z hz hz'
    exact hz'.trans_le (chord_le P hl hz)
  intro b hb
  let T := A ∩ {w | b ≤ Y w}
  have ht : IsClosed (Prod.fst '' T) :=
    ((P.compact.inter_right (isClosed_le continuous_const
      Y.continuous_of_finiteDimensional)).image continuous_fst).isClosed
  have hn : x∉Prod.fst '' T := by
    rintro ⟨w,⟨hw,hb'⟩,rfl⟩
    exact (not_le.mpr hb) ((show b ≤ Y w from hb').trans (P.bound _ hw))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ht.isOpen_compl.mem_nhds hn)] with z hz hz'
  obtain ⟨w,hw,hx',hy⟩ := P.att _ hz
  exact lt_of_not_ge (fun h => hz' ⟨w,⟨hw,show b ≤ Y w by rwa [hy]⟩,hx'⟩)
end Curve

end Planar.LP
