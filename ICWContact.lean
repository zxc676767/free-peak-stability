import ICWMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

/-- The selected radial normal exposes the marked point. -/
def contact (K : Set (Space n)) (p : Space n) : Set (Dir n) :=
  {ω : Dir n | nu K 0 ω p = 1}

theorem contact_meas (K : Set (Space n)) (p : Space n) :
    NullMeasurableSet (contact K p) (σ n) := by
  have hm : AEMeasurable (fun ω => nu K 0 ω p) (σ n) :=
    (ContinuousLinearMap.apply ℝ ℝ p).continuous.measurable.comp_aemeasurable (nu_meas K 0)
  exact hm.nullMeasurableSet_preimage (measurableSet_singleton (1:ℝ))

/-- A Borel mask for the selected normal, up to an angular null set. -/
theorem contact_rep (K : Set (Space n)) (p : Space n) :
    ∃ C : Set (Dir n), MeasurableSet C ∧ contact K p =ᵐ[σ n] C :=
  contact_meas K p

/-- Even at a singular direction the definition of the selected normal
uses either a supporting functional or zero. Both obey the upper bound. -/
theorem nu_le_one (K : Set (Space n)) (ω : Dir n) (hp : p∈K) :
    nu K 0 ω p ≤ 1 := by
  unfold nu
  split
  next h =>
    unfold LD.normal
    split
    next ht =>
      have hh : p ∈ (prof h.1 h.2).body := by
        change p∈center K 0
        rwa [center_id]
      exact ht.choose_spec.1 p hh
    next => simp
  next => simp

theorem contact_interior (hp : p∈interior K) : contact K p = ∅ := by
  have ht : Tendsto (fun a : ℝ => a • p) (𝓝[>] (1:ℝ)) (𝓝 p) := by
    simpa only [id_eq,one_smul] using
      ((continuous_id.smul (continuous_const (y:=p))).continuousWithinAt
        (x:=(1:ℝ)) (s:=Ioi 1)).tendsto
  have h₁ : ∀ᶠ a : ℝ in 𝓝[>] 1, 1<a := self_mem_nhdsWithin
  have h₂ : ∀ᶠ a : ℝ in 𝓝[>] 1, a • p ∈ K := ht (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨a,ha,hk⟩ := (h₁.and h₂).exists
  ext ω
  simp only [mem_empty_iff_false,iff_false]
  intro hω
  have hu := nu_le_one K ω hk
  rw [map_smul,smul_eq_mul,show nu K 0 ω p=1 from hω,mul_one] at hu
  exact (not_le.mpr (show 1<a from ha)) hu

theorem contact_segment (hu : u∈K) (hv : v∈K) (hp : p∈openSegment ℝ u v) :
    contact K p = contact K u ∩ contact K v := by
  obtain ⟨a,c,ha,hc,hac,rfl⟩ := hp
  ext ω
  change nu K 0 ω (a • u + c • v) = 1 ↔ nu K 0 ω u = 1 ∧ nu K 0 ω v = 1
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h₁ := nu_le_one K ω hu
  have h₂ := nu_le_one K ω hv
  constructor
  · intro he
    constructor
    · apply h₁.eq_or_lt.resolve_right
      intro hl
      linarith only [he,hac,mul_lt_mul_of_pos_left hl ha,mul_le_mul_of_nonneg_left h₂ hc.le]
    · apply h₂.eq_or_lt.resolve_right
      intro hl
      linarith only [he,hac,mul_lt_mul_of_pos_left hl hc,mul_le_mul_of_nonneg_left h₁ ha.le]
  · rintro ⟨h,h'⟩
    rw [h,h',mul_one,mul_one,hac]

end Planar.ICW
