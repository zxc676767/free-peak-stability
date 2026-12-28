import JBRecover
import JRVersion

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JB
open QP
variable {n : ℕ} {ν : Measure (Vec n)} {p : Vec n → ℝ} {x y : Vec n} {t u : ℝ}
open JD Metric
variable {P : Measure SeqR} {T : SeqR →L[ℝ] Vec n} {a b r : ℝ}

theorem approx (hx : 0 < candidate ν x) {ε : ℝ} (he : 0 < ε) :
    Real.log (candidate ν x)-ε ∈ slice ν x := by
  rw [log_candidate (positive.mp hx)]
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup (positive.mp hx) (sub_lt_self _ he)
  exact (show ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp u ≤ avg ν x r from hu).mono
    fun _ hr => (Real.exp_le_exp.mpr hu'.le).trans hr

theorem concave [IsProbabilityMeasure P] (h : PL.LC P) (ha : P.map T ≪ volume) :
    ConcaveOn ℝ {x | 0 < candidate (P.map T) x}
      (fun x => Real.log (candidate (P.map T) x)) := by
  have hp {x y : Vec n} (hx : 0 < candidate (P.map T) x)
      (hy : 0 < candidate (P.map T) y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
      (slice (P.map T) (a • x+b • y)).Nonempty :=
    ⟨_,combine h (approx hx one_pos) (approx hy one_pos) ha hb he⟩
  constructor
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl|ha
    · rw [zero_add] at hab;simpa [hab] using hy
    rcases hb.eq_or_lt with rfl|hb
    · rw [add_zero] at hab;simpa [hab] using hx
    exact positive.mpr (hp hx hy ha hb hab)
  intro x hx y hy a b hu hv hab
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_add] at hab;simp [hab]
  rcases hv.eq_or_lt with rfl|hv
  · rw [add_zero] at hab;simp [hab]
  dsimp only
  rw [smul_eq_mul,smul_eq_mul,log_candidate (hp hx hy hu hv hab)]
  apply le_of_forall_pos_le_add
  intro ε he
  have hh := le_csSup (bounded h ha _) (combine h (approx hx he) (approx hy he) hu hv hab)
  linarith only [hh,congrArg (fun t => t*ε) hab]

theorem projected [IsProbabilityMeasure P] (h : PL.LC P) (ha : P.map T ≪ volume) :
    ∃ q : Vec n → ℝ, UpperSemicontinuous q ∧ (∀ x, 0 ≤ q x) ∧
      ConcaveOn ℝ {x | 0 < q x} (fun x => Real.log (q x)) ∧
      P.map T = volume.withDensity (fun x => ENNReal.ofReal (q x)) := by
  letI : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map T.continuous.measurable.aemeasurable
  obtain ⟨f,hm,hn,he,ht⟩ := differentiate ha
  let p := candidate (P.map T)
  have hae : p =ᵐ[volume] f := ht.mono fun x hx => recover (bounded h ha x) (hn x) hx
  have hp : ∀ᵐ y ∂P.map T, 0 < f y := by
    rw [he,ae_withDensity_iff hm.ennreal_ofReal]
    filter_upwards with y hy
    exact (hn y).lt_of_ne fun hh => hy (by rw [← hh,ENNReal.ofReal_zero])
  have hc := concave h ha
  have hi : (interior {x | 0 < p x}).Nonempty := by
    have hz : ∀ᵐ x ∂volume, x ∉ frontier {x | 0 < p x} := by
      simp only [ae_iff,not_not,setOf_mem_eq]
      exact hc.1.addHaar_frontier volume
    obtain ⟨x,hx,he',hz'⟩ := (hp.and ((hae.and hz).filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr ha))).exists
    have hh : x ∈ {x | 0 < p x} := (show 0 < p x by rwa [he'])
    exact ⟨x,by by_contra hs;exact hz' ⟨subset_closure hh,hs⟩⟩
  obtain ⟨q,hq,hv,hg,hs⟩ := JR.version hc (candidate_nn _) hi
  exact ⟨q,hq,hv,hg,he.trans (withDensity_congr_ae ((hs.trans hae).symm.mono
    fun _ hx => congrArg ENNReal.ofReal hx))⟩

end Planar.JB
