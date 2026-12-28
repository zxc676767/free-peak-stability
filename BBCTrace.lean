import BBCResult
import YRMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBC
open Dimension ND NP NJ OQ ON
variable {m : ℕ} {A B C D K : Set (Space (m+2))} {k : ℝ}

open OP

def trace (K A B : Set (Space (m+2))) (ω : Dir (m+2)) :=
  supVal B (nu K 0 ω) - supVal A (nu K 0 ω)

theorem square (hk : PR.Solid K) (hz : 0∈interior K) (ha : PR.Solid A) (hb : PR.Solid B) :
    MemLp (trace K A B) 2 (σ (m+2)) := by
  obtain ⟨_,L,hL,hν,_⟩ := Near.normals (constant_near K) hk (fun _ => hk) hz
  obtain ⟨R,hR⟩ := Near.support_bound ha (fun _ => ha) (constant_near A) hL
  obtain ⟨S,hS⟩ := Near.support_bound hb (fun _ => hb) (constant_near B) hL
  have h₁ := (sup_cont hb.compact).measurable.comp_aemeasurable (nu_meas K 0)
  have h₂ := (sup_cont ha.compact).measurable.comp_aemeasurable (nu_meas K 0)
  apply MemLp.of_bound (h₁.sub h₂).aestronglyMeasurable (S+R)
  obtain ⟨_,hr⟩ := hR.exists
  obtain ⟨_,hs⟩ := hS.exists
  filter_upwards [hν] with ω hω
  rw [Real.norm_eq_abs]
  exact (abs_sub ..).trans (add_le_add (hs _ hω) (hr _ hω))

theorem motion (hk : PR.Solid K) (hz : 0∈interior K) (ha : PR.Solid A) (hb : PR.Solid B) :
    QC.Motion K (fun j => ON.segment K B (shrink j)) (fun j => ON.segment K A (shrink j))
      shrink (trace K A B) := by
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  have hm := square hk hz ha hb
  have he (j : ℕ) : Diff (ON.segment K A (shrink j)) (ON.segment K B (shrink j))
      A B (shrink j) := by
    intro p
    rw [support hk ha (hi j),support hk hb (hi j)]
    ring
  have ht {X : Set (Space (m+2))} (hx : PR.Solid X) :
      Tendsto (fun j => OQ.error 2 (ON.segment K X (shrink j)) (ON.segment K A (shrink j))
        (ON.segment K B (shrink j)) 0 (shrink j) (trace K A B)) atTop (𝓝 0) := by
    have hl := loss_limit hk ha hb (fun j => stable hk hx (hi j)) (fun _ => ha) (fun _ => hb)
      (collapse hk hx hi shrink_lim) (constant_near A) (constant_near B) hz (good_two hm) 1
    rw [show (∫ ω, OQ.loss 2 K A B 0 1 (trace K A B) ω ∂σ (m+2))=0 by simp [OQ.loss,trace]] at hl
    exact hl.congr (fun j => (convert_error (he j) (shrink_in j).1).symm)
  exact ⟨by omega,hk,hz,fun j => stable hk hb (hi j),fun j => stable hk ha (hi j),
    collapse hk hb hi shrink_lim,collapse hk ha hi shrink_lim,fun j => (shrink_in j).1,
    shrink_lim,hm,ht hb,ht ha⟩

theorem first_integral (hk : PR.Solid K) (hz : 0∈interior K)
    (ha : PR.Solid A) (hb : PR.Solid B) :
    OQ.linear K A B = ∫ ω, power K ω * trace K A B ω ∂σ (m+2) := by
  have h := motion hk hz ha hb
  have hi := fun j => Ioo_subset_Icc_self (shrink_in j)
  obtain ⟨_,_,h₁⟩ := PC.inner hk hz h.left h.first
  obtain ⟨_,_,h₂⟩ := PC.inner hk hz h.right h.last
  have he : (path K B-path K A).eval 0=0 := by
    rw [Polynomial.eval_sub,OQ.start hk hb,OQ.start hk ha,sub_self]
  unfold OQ.linear
  rw [←Polynomial.eval_sub,←Polynomial.derivative_sub]
  apply OQ.first he (fun j => (shrink_in j).1) shrink_lim
  refine (YR.radial h).integral.congr' ?_
  filter_upwards [h₁,h₂] with j h₁' h₂'
  obtain ⟨h₃,h₄⟩ := power_mass h.pos (h.left j) h₁'.1
  obtain ⟨h₅,h₆⟩ := power_mass h.pos (h.right j) h₂'.1
  rw [integral_div,integral_sub h₃ h₅,h₄,h₆,Polynomial.eval_sub,
    OQ.value hk hb (hi j),OQ.value hk ha (hi j)]
  have hp := (shrink_in j).1
  field_simp
  ring

end Planar.BBC