import QPSeries
import QEPush
import JHBase
import JABase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {R T : Measure ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


def plus (R T : Measure ℝ) := (R.prod T).map (fun z => z.1 + z.2)

instance plus_prob [IsProbabilityMeasure R] [IsProbabilityMeasure T] :
    IsProbabilityMeasure (plus R T) :=
  isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable

structure Cert (μ : Measure X) (R : Measure ℝ) (v a : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  has : ∃ U, Spec μ id U v a ∧ MeasurePreserving U μ R

theorem Cert.mom (h : Cert μ R v a) : Moments R (fun x => x) v a := by
  obtain ⟨U,g,hm⟩ := h.has
  rw [← hm.map_eq]
  exact QE.push_moments g.moments

theorem Cert.rprob (h : Cert μ R v a) : IsProbabilityMeasure R := by
  letI := h.prob
  obtain ⟨U,_,hm⟩ := h.has
  rw [← hm.map_eq]
  exact isProbabilityMeasure_map hm.measurable.aemeasurable

theorem of_spec [IsProbabilityMeasure μ] (g : Spec μ F U v a) (hm : MeasurePreserving U μ R) :
    Cert (μ.map F) R v a := by
  obtain ⟨p,c,hp,hn,hs,he,ha⟩ := g.law
  let Z := fun x => -Real.log (p x)-c
  have hz : Measurable Z := hp.log.neg.sub measurable_const
  have hR : MeasurePreserving Z (μ.map F) R := by
    refine ⟨hz,?_⟩
    rw [Measure.map_map hz g.meas,← hm.map_eq]
    exact Measure.map_congr (ha.mono fun x hx => by simp [Z,hx.2])
  refine ⟨isProbabilityMeasure_map g.meas.aemeasurable,Z,
    ⟨measurable_id,?_,p,c,hp,hn,hs,by rw [Measure.map_id,he],?_⟩,hR⟩
  · have hh := QE.push_moments g.moments
    rw [hm.map_eq] at hh
    exact hh.pull hR
  · have h₀ := (ae_map_iff g.meas.aemeasurable (hp measurableSet_Ioi)).mpr
      (show ∀ᵐ x ∂μ, 0 < p (F x) from ha.mono fun _ hx => hx.1)
    exact h₀.mono fun x hx => ⟨hx,by simp [Z]⟩

theorem Cert.prod (h : Cert μ R v a) (g : Cert ν T w b) [SFinite (volume : Measure Y)] :
    Cert (μ.prod ν) (plus R T) (v+w) (a+b) := by
  letI := h.prob
  letI := g.prob
  letI := h.rprob
  obtain ⟨U,s,hm⟩ := h.has
  obtain ⟨W,q,hn⟩ := g.has
  exact ⟨inferInstance,_,s.prod q,(show MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2)
    (R.prod T) (plus R T) from ⟨measurable_fst.add measurable_snd,rfl⟩).comp (hm.prod hn)⟩

theorem Cert.pull (g : Cert ν R v a) {e : X ≃ᵐ Y} (he : Chart μ ν e) : Cert μ R v a := by
  obtain ⟨U,q,hu⟩ := g.has
  letI := g.prob
  have hh := he.source.symm _
  exact ⟨by rw [← hh.map_eq];exact isProbabilityMeasure_map e.symm.measurable.aemeasurable,
    _,q.pull (F:=id) he (fun _ => rfl),hu.comp he.source⟩

end Planar.JP
