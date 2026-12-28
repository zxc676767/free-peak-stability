import JBBall
import JDMid

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JB
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}
open JD Metric
variable {P : Measure SeqR} {T : SeqR →L[ℝ] Vec n} {a b r : ℝ}

def candidate (ν : Measure (Vec n)) (x : Vec n) :=
  if (slice ν x).Nonempty then Real.exp (sSup (slice ν x)) else 0

theorem candidate_nn (ν : Measure (Vec n)) (x : Vec n) : 0 ≤ candidate ν x := by
  rw [candidate]; split <;> positivity

theorem positive : 0 < candidate ν x ↔ (slice ν x).Nonempty := by
  by_cases h : (slice ν x).Nonempty <;> simp [candidate,h,Real.exp_pos]

theorem log_candidate (h : (slice ν x).Nonempty) :
    Real.log (candidate ν x) = sSup (slice ν x) := by rw [candidate,if_pos h,Real.log_exp]

theorem lower (ht : Tendsto (avg ν x) (𝓝[>] 0) (𝓝 a)) (hu : Real.exp u < a) :
    u ∈ slice ν x :=
  (ht.eventually (lt_mem_nhds hu)).mono fun _ hy => le_of_lt hy

theorem upper (ht : Tendsto (avg ν x) (𝓝[>] 0) (𝓝 a)) (hu : u ∈ slice ν x) :
    Real.exp u ≤ a := ge_of_tendsto ht hu

theorem bounded [IsProbabilityMeasure P] (h : PL.LC P) (ha : P.map T ≪ volume) (x : Vec n) :
    BddAbove (slice (P.map T) x) := by
  letI : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map T.continuous.measurable.aemeasurable
  obtain ⟨f,hm,hn,he,ht⟩ := differentiate ha
  obtain ⟨y,hp,hy,hz⟩ := JD.midpoint x hm hn he ht
  let z := (1/2:ℝ) • x+(1/2:ℝ) • y
  have hh : Real.log (f y/2) ∈ slice (P.map T) y :=
    lower hy (by rw [Real.exp_log (by positivity)];linarith)
  refine ⟨2*Real.log (f z)-Real.log (f y/2),fun u hu => ?_⟩
  have he' : Real.exp ((1/2:ℝ)*u+(1/2:ℝ)*Real.log (f y/2)) ≤ f z :=
    upper hz (combine h hu hh (by norm_num) (by norm_num) (by norm_num))
  have hk := Real.log_le_log (Real.exp_pos _) he'
  rw [Real.log_exp] at hk
  linarith only [hk]

theorem recover (hb : BddAbove (slice ν x)) (hn : 0 ≤ a)
    (ht : Tendsto (avg ν x) (𝓝[>] 0) (𝓝 a)) : candidate ν x = a := by
  by_cases h : (slice ν x).Nonempty
  · obtain ⟨u,hu⟩ := id h
    have hp := (Real.exp_pos _).trans_le (upper ht hu)
    apply Real.log_injOn_pos (positive.mpr h) hp
    rw [log_candidate h]
    apply le_antisymm
    · refine csSup_le h fun t ht' => ?_
      exact (Real.log_exp t) ▸ Real.log_le_log (Real.exp_pos _) (upper ht ht')
    apply le_of_forall_pos_le_add
    intro ε hε
    have hi := lower ht (u:=Real.log a-ε)
      (by rw [← Real.lt_log_iff_exp_lt hp];linarith)
    linarith only [le_csSup hb hi]
  rw [candidate,if_neg h]
  exact le_antisymm hn (not_lt.mp fun hp =>
    h ⟨Real.log (a/2),lower ht (by rw [Real.exp_log (by positivity)];linarith)⟩)

end Planar.JB
