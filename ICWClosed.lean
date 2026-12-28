import ICWContact
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

open KY LD

/-- A support-plane description independent of all measurable selections. -/
def supportMask (K : Set (Space n)) (p : Space n) : Set (Dir n) :=
  {ω : Dir n | ∃ l ∈ bodyPolar K, l p = 1 ∧ (gauge K ω.1)⁻¹ * l ω.1 = 1}

theorem mask_compact (hz : 0∈interior K) (hk : PR.Solid K) (p : Space n) :
    IsCompact (supportMask K p) := by
  let B := bodyPolar K ∩ {l : Dual n | l p = 1}
  have hb : IsCompact B := (bodyPolar_compact hz).inter_right
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ p).continuous continuous_const)
  let C := (univ ×ˢ B) ∩
    {t : Dir n × Dual n | (gauge K t.1.1)⁻¹ * t.2 t.1.1 = 1}
  have hr : Continuous (fun ω : Dir n => (gauge K ω.1)⁻¹) := by
    have hh := rep_cont (prof hk hz)
    change Continuous (fun ω : Dir n => (gauge (center K 0) ω.1)⁻¹) at hh
    rwa [center_id] at hh
  have hc : IsCompact C := by
    apply (isCompact_univ.prod hb).inter_right
    apply isClosed_eq _ continuous_const
    exact (hr.comp continuous_fst).mul
      (continuous_snd.clm_apply (continuous_subtype_val.comp continuous_fst))
  have he : supportMask K p = Prod.fst '' C := by
    ext ω
    constructor
    · rintro ⟨l,hl,hp,he⟩
      exact ⟨(ω,l),⟨⟨mem_univ _,hl,hp⟩,he⟩,rfl⟩
    · rintro ⟨⟨y,l⟩,⟨⟨_,hl,hp⟩,he⟩,rfl⟩
      exact ⟨l,hl,hp,he⟩
  rw [he]
  exact hc.image continuous_fst

theorem mask_ae (hk : PR.Solid K) (hz : 0∈interior K) :
    ∀ᵐ ω ∂σ n, ∀ p : Space n, ω ∈ contact K p ↔ ω ∈ supportMask K p := by
  let P := prof hk hz
  have he : P.body = K := center_id K
  filter_upwards [normal_ae P,rep_ae P] with ω hw hr
  intro p
  change nu K 0 ω p=1 ↔ ∃ l ∈ bodyPolar K, l p = 1 ∧ (gauge K ω.1)⁻¹ * l ω.1 = 1
  rw [show nu K 0 ω=normal P ω from dif_pos ⟨hk,hz⟩,←he]
  change _ ↔ ∃ l ∈ bodyPolar P.body, l p = 1 ∧ rep P ω * l ω.1 = 1
  rw [←hr]
  constructor
  · exact fun h => ⟨normal P ω,hw.1.1,h,hw.1.2⟩
  · rintro ⟨l,hl,hp,hh⟩
    exact (hw.2 l ⟨hl,hh⟩) ▸ hp

theorem contact_mask (hk : PR.Solid K) (hz : 0∈interior K) (p : Space n) :
    contact K p =ᵐ[σ n] supportMask K p := by
  filter_upwards [mask_ae hk hz] with ω hω
  exact propext (hω p)

end Planar.ICW
