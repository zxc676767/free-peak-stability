import OPBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable [Nontrivial (Space n)]


def dir (x : Space n) : Dir n :=
  if h : x≠0 then (homeomorphUnitSphereProd (Space n) ⟨x,h⟩).1
  else (homeomorphUnitSphereProd (Space n)
    ⟨(exists_ne (0:Space n)).choose,(exists_ne (0:Space n)).choose_spec⟩).1

theorem dir_val (x : ({(0:Space n)}ᶜ : Set (Space n))) :
    dir x.1 = (homeomorphUnitSphereProd (Space n) x).1 := by
  rw [dir,dif_pos (show x.1≠0 from x.2)]

theorem dir_smul (ω : Dir n) (ht : 0<t) : dir (t • ω.1)=ω := by
  let e := homeomorphUnitSphereProd (Space n)
  have h := dir_val (e.symm (ω,⟨t,ht⟩))
  exact h.trans (congrArg Prod.fst (e.apply_symm_apply _))

theorem dir_meas : Measurable (dir (n:=n)) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have he : {x : Space n | x ≠ 0}.restrict dir =
      fun x => (homeomorphUnitSphereProd (Space n) x).1 := funext dir_val
  rw [he]
  exact (homeomorphUnitSphereProd (Space n)).measurable.fst

theorem through {Q : Space n → Prop} (h : ∀ᵐ ω ∂σ n, ∀ (t : ℝ), 0<t → Q (t • ω.1)) :
    ∀ᵐ x ∂volume, Q x := by
  let e := homeomorphUnitSphereProd (Space n)
  have he := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurableSet_singleton (0:Space n)).compl
  have hu : ∀ᵐ p : Dir n × Ipos ∂(σ n).prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Space n)-1)), Q (e.symm p).1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    exact hp p.2.1 p.2.2
  rw [← he.map_eq,e.measurableEmbedding.ae_map_iff] at hu
  simp only [Homeomorph.symm_apply_apply] at hu
  rw [← (MeasurableEmbedding.subtype_coe hm).ae_map_iff
      (p:=fun x => Q x),map_comap_subtype_coe hm,restrict_compl_singleton] at hu
  exact hu

omit [Nontrivial (Space n)] in
theorem from_space {Q : Space n → Prop} (h : ∀ᵐ x ∂volume, Q x) :
    ∀ᵐ ω ∂σ n, ∀ᵐ t ∂volume.restrict Ipos, Q (t • ω.1) := by
  let e := homeomorphUnitSphereProd (Space n)
  have he := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  have hm := (measurableSet_singleton (0:Space n)).compl
  have hu : ∀ᵐ p : Dir n × Ipos ∂(σ n).prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Space n)-1)), Q (e.symm p).1 := by
    rw [← he.map_eq,e.measurableEmbedding.ae_map_iff]
    simp only [Homeomorph.symm_apply_apply]
    rw [← (MeasurableEmbedding.subtype_coe hm).ae_map_iff
      (p:=fun x => Q x),map_comap_subtype_coe hm]
    exact ae_restrict_of_ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hu] with ω hω
  rw [← map_comap_subtype_coe measurableSet_Ioi,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff]
  rw [Measure.volumeIoiPow,ae_withDensity_iff (measurable_subtype_coe.pow_const _).ennreal_ofReal] at hω
  filter_upwards [hω] with t ht
  exact ht (ENNReal.ofReal_pos.mpr (pow_pos t.2.out _)).ne'

theorem lift_meas {E : Type*} [MeasurableSpace E] {f : Dir n → E}
    (hf : AEMeasurable f (σ n)) : AEMeasurable (f ∘ dir) volume := by
  refine ⟨(hf.mk f) ∘ dir,hf.measurable_mk.comp dir_meas,through ?_⟩
  filter_upwards [hf.ae_eq_mk] with ω hω t ht
  simpa only [Function.comp_apply,dir_smul ω ht] using hω

end Planar.OP
