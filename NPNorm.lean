import NPContact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.NP
open Dimension LV NJ
variable {n : ℕ} {A B C K G : Set (Space n)} {X Y : Space n → Space n}
  {w x y z : Space n} {ω : Dir n} {m D R δ M : ℝ} {p : Space n →L[ℝ] ℝ}


abbrev Dual (n : ℕ) := Space n →L[ℝ] ℝ

open LD KY
theorem norm_meas (J : LD.Profile (volume : Measure (Space n))) :
    AEMeasurable (normal J) (σ n) := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace (Dir n) (σ n)) (Dual n) _ _ (normal J)
  apply measurable_of_isClosed
  intro s hs
  let B := bodyPolar J.body ∩ s
  have hb : IsCompact B := (bodyPolar_compact J.hi).inter_right hs
  let C := (univ ×ˢ B) ∩
    {p : Dir n × Dual n | rep J p.1 * p.2 p.1.1 = 1}
  have hc : IsCompact C := by
    apply (isCompact_univ.prod hb).inter_right
    apply isClosed_eq _ continuous_const
    exact ((rep_cont J).comp continuous_fst).mul
      (continuous_snd.clm_apply (continuous_subtype_val.comp continuous_fst))
  refine ⟨Prod.fst '' C,(hc.image continuous_fst).measurableSet,?_⟩
  filter_upwards [normal_ae J,rep_ae J] with ω hw hr
  apply propext
  constructor
  · intro h
    exact ⟨(ω,normal J ω),⟨⟨mem_univ _,hw.1.1,h⟩,by
      change rep J ω * normal J ω ω.1 = 1
      rw [←hr,hw.1.2]⟩,rfl⟩
  rintro ⟨⟨y,p⟩,⟨⟨_,hp,h⟩,he⟩,rfl⟩
  exact (hw.2 p ⟨hp,by rw [hr];exact he⟩) ▸ h

theorem eval_meas {J : Dir n → Dual n} {f : Dir n → Space n}
    (hJ : AEMeasurable J (σ n)) (hf : AEMeasurable f (σ n)) :
    AEMeasurable (fun ω => J ω (f ω)) (σ n) :=
  (show Continuous (fun p : Dual n × Space n => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).measurable.comp_aemeasurable (hJ.prodMk hf)

end Planar.NP
