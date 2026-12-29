import JIFluctuations
import Z7LResult
import JMTransfer
import JRVersion

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7D
open Dimension
variable {n : ℕ} {f : Space n → ℝ}

/-- The input density may have arbitrary log-concave boundary values. -/
theorem usc_version (hf : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hs : ConcaveOn ℝ (positive f) (fun x => Real.log (f x))) :
    ∃ g : Space n → ℝ, ND.Law 0 g ∧ g =ᵐ[volume] f := by
  let p := fun x => f ((JZ.coords n).symm x)
  let e := JZ.coords n
  have hv : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  have he (x) : p (e x) = f x := by simp [p,e]
  have hp : ConcaveOn ℝ {x | 0 < p x} (fun x => Real.log (p x)) := by
    constructor
    · intro x hx y hy a b ha hb hu
      exact hs.1 (show e.symm x ∈ _ from hx) (show e.symm y ∈ _ from hy) ha hb hu
    intro x hx y hy a b ha hb hu
    exact hs.2 (show e.symm x ∈ _ from hx) (show e.symm y ∈ _ from hy) ha hb hu
  have hi : (interior {x | 0 < p x}).Nonempty := by
    by_contra h
    have ha : ∀ᵐ x ∂volume, x ∉ frontier {x | 0 < p x} := by
      simp only [ae_iff,not_not,setOf_mem_eq]
      exact hp.1.addHaar_frontier volume
    have hz : f =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hv.quasiMeasurePreserving.ae ha] with x hx
      exact le_antisymm (le_of_not_gt fun hh => hx
        ⟨subset_closure (show 0 < p (e x) by rwa [he]),fun hy => h ⟨_,hy⟩⟩) (hf _)
    rw [integral_congr_ae hz,integral_zero] at hm
    exact zero_ne_one hm
  obtain ⟨q,hq,hn,hc,hv'⟩ := JR.version hp (fun _ => hf _) hi
  have hg : JZ.euclidean q =ᵐ[volume] f := by
    filter_upwards [hv.quasiMeasurePreserving.ae hv'] with x hx
    exact hx.trans (he _)
  have hi' : Integrable f := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  refine ⟨JZ.euclidean q,⟨fun _ => hn _,hi'.congr hg.symm,(integral_congr_ae hg).trans hm,
    hq.comp_continuous (JZ.coord_cont _),fun h => (lt_irrefl _ h).elim,fun _ => ?_,
    fun h => (lt_irrefl _ h).elim⟩,hg⟩
  constructor
  · intro x hx y hy a b ha hb hu
    exact hc.1 (show e x ∈ _ from hx) (show e y ∈ _ from hy) ha hb hu
  intro x hx y hy a b ha hb hu
  exact hc.2 (show e x ∈ _ from hx) (show e y ∈ _ from hy) ha hb hu


open JI

def rawKol (f : Space n → ℝ) :=
  ⨆ t : ℝ, |(sampling f).real
    {x | (-Real.log (f x) - shannon f) / Real.sqrt (varentropy f) ≤ t} - QC.Phi t|

/-- A representative-free form with the original information -log f.
The input requires neither upper semicontinuity nor a third moment assumption. -/
theorem linear_raw (hn : 0 < n) (hf : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hs : ConcaveOn ℝ (positive f) (fun x => Real.log (f x)))
    (hv : 0 < varentropy f) :
    rawKol f ≤ Z7.universal * (1/Real.sqrt n + (1-varentropy f/n)) := by
  obtain ⟨g,hg,he⟩ := usc_version hf hm hs
  have hp : sampling f = sampling g :=
    withDensity_congr_ae (he.symm.mono fun _ hx => congrArg ENNReal.ofReal hx)
  have hh : shannon f = shannon g := by
    unfold shannon
    congr 1
    exact integral_congr_ae (he.symm.mono fun _ hx => by dsimp; rw [hx])
  have ha : 0 < 1+(n:ℝ)*0 := by simp
  have hc : (fun x => -Real.log (f x)-shannon f) =ᵐ[sampling g]
      (fun x => information g x-BL.mean g) := by
    refine EventuallyEq.trans ?_ (centered_shannon hg hn ha)
    rw [EventuallyEq,sampling,ae_withDensity_iff hg.usc.measurable.ennreal_ofReal]
    filter_upwards [he] with x hx _
    rw [hx,hh]
  have he' : varentropy f = BL.variance g := by
    rw [varentropy,hp,BL.variance]
    exact integral_congr_ae (hc.pow_const 2)
  have hd : rawKol f = QC.kol g := by
    rw [rawKol,hp,he',QC.kol]
    congr 1
    funext t
    have he'' : (sampling g).real
        {x | (-Real.log (f x)-shannon f)/Real.sqrt (BL.variance g) ≤ t} =
        QC.cdf g t := by
      rw [QC.cdf,Measure.real,Measure.real]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hc] with x hx
      change ((-Real.log (f x)-shannon f)/Real.sqrt (BL.variance g) ≤ t) =
        ((information g x-BL.mean g)/Real.sqrt (BL.variance g) ≤ t)
      rw [hx]
    rw [he'']
  rw [he'] at hv
  rw [hd,he']
  exact Z7.linear hn hg hv

theorem linear_marginal {ν : Measure (QP.Vec n)} {p : QP.Vec n → ℝ}
    [IsProbabilityMeasure ν] (hn : 0 < n) (h : QP.Density ν p)
    (hv : 0 < QP.variance ν p) :
    JM.distance ν p ≤ Z7.universal * (1/Real.sqrt n + (1-QP.variance ν p/n)) := by
  obtain ⟨f,hf,_,he,_,_,hk⟩ := JM.transfer h
  rw [hk,he]
  exact Z7.linear hn hf (he ▸ hv)

end Planar.Z7D
