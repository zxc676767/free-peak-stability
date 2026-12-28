import IBFPolar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

/-- Gauge about a specified vertex p, evaluated on the radial boundary chart about 0. -/
def xi (K : Set (Space n)) (p : Space n) (ω : Dir n) :=
  gauge (center K p) (point K ω - p)

theorem point_mem (hk : PR.Solid K) (h₀ : 0∈interior K) (ω : Dir n) : point K ω ∈ K := by
  have h := ray_mem hk h₀ ω _ ⟨radius_pos hk h₀ ω,le_rfl⟩
  simpa only [zero_add,radius,OP.center_id,point,OP.reach] using h

theorem point_continuous (hk : PR.Solid K) (h₀ : 0∈interior K) : Continuous (point K) := by
  have h := (radius_c hk h₀).smul (continuous_subtype_val : Continuous (fun ω : Dir n => ω.1))
  simpa only [radius,OP.center_id,point,OP.reach] using h

theorem cut_iff : x ∈ cut p a '' K ↔ x-p ∈ a • center K p := by
  have he (y : Space n) : cut p a y - p = a • (y-p) := by
    rw [cut,sub_smul,one_smul,smul_sub]
    abel
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y-p,show p+(y-p)∈K by simpa using hy,(he y).symm⟩
  rintro ⟨y,hy,h⟩
  refine ⟨p+y,hy,?_⟩
  have he' : cut p a (p+y) - p = x-p := by
    rw [he,add_sub_cancel_left]
    exact h
  exact sub_left_inj.mp he'

private theorem cut_mono (hc : Convex ℝ K) (hp : p ∈ K) (hb : 0 ≤ b) (hba : b ≤ a) :
    cut p b '' K ⊆ cut p a '' K := by
  intro y hy
  rcases (hb.trans hba).eq_or_lt with h | ha
  · rwa [← le_antisymm hba (h ▸ hb)]
  rw [cut_iff] at hy ⊢
  rcases hy with ⟨x,hx,rfl'⟩
  have hc' : Convex ℝ (center K p) := hc.translate_preimage_right p
  have hp' : (0 : Space n) ∈ center K p := by simpa [NJ.center] using hp
  have hb' : 0 ≤ b/a := div_nonneg hb ha.le
  have hba' : b/a ≤ 1 := (div_le_one ha).mpr hba
  refine ⟨(b/a) • x,?_,?_⟩
  · simpa only [smul_zero,zero_add] using hc' hp' hx (sub_nonneg.mpr hba') hb'
      (sub_add_cancel 1 (b/a))
  simp only [smul_smul,mul_div_cancel₀ _ ha.ne']
  exact rfl'

theorem gauge_cut (hk : PR.Solid K) (hx : x∈K) (p : Space n) :
    gauge (center K p) (x-p) ∈ Icc (0:ℝ) 1 ∧
    x ∈ cut p (gauge (center K p) (x-p)) '' K := by
  let F := {a ∈ Icc (0:ℝ) 1 | x ∈ cut p a '' K}
  have h1 : (1:ℝ) ∈ F :=
    ⟨⟨zero_le_one,le_rfl⟩,x,hx,by simp [cut]⟩
  have hk' : IsCompact F := by
    let E := {z : ℝ × Space n | cut p z.1 z.2 = x}
    have he : IsClosed E := isClosed_eq (show Continuous (fun z : ℝ × Space n =>
      cut p z.1 z.2) by unfold cut; fun_prop) continuous_const
    have h : F = Prod.fst '' ((Icc (0:ℝ) 1 ×ˢ K) ∩ E) := by
      ext u
      constructor
      · rintro ⟨hu,v,hv,h'⟩
        exact ⟨(u,v),⟨⟨hu,hv⟩,h'⟩,rfl⟩
      rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,h'⟩,rfl⟩
      exact ⟨hu,v,hv,h'⟩
    rw [h]
    exact ((isCompact_Icc.prod hk.compact).inter_right he).image continuous_fst
  obtain ⟨u,hu,hmin⟩ := hk'.exists_isLeast ⟨1,h1⟩
  have he : gauge (center K p) (x-p)=u := by
    refine le_antisymm (gauge_le_of_mem hu.1.1 (cut_iff.mp hu.2)) ?_
    apply le_csInf (show {r : ℝ | 0 < r ∧ x-p ∈ r • center K p}.Nonempty from
      ⟨1,zero_lt_one,cut_iff.mp h1.2⟩)
    rintro r ⟨hr,hx'⟩
    rcases le_total r 1 with h | h
    · exact hmin ⟨⟨hr.le,h⟩,cut_iff.mpr hx'⟩
    exact hu.1.2.trans h
  rw [he]
  exact hu

theorem xi_le (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) (ha : 0 ≤ a) :
    xi K p ω ≤ a ↔ point K ω ∈ cut p a '' K :=
  ⟨fun h => cut_mono hk.convex hp (gauge_nonneg _) h
    (gauge_cut hk (point_mem hk h₀ ω) p).2, fun h => gauge_le_of_mem ha (cut_iff.mp h)⟩

theorem xi_measurable (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    Measurable (xi K p) := by
  apply measurable_of_Iic
  intro a
  rcases le_or_gt 0 a with ha | ha
  · simp only [Set.preimage, mem_Iic, xi_le hk h₀ hp ha]
    exact (hk.compact.image (cut_continuous p a)).measurableSet.preimage
      (point_continuous hk h₀).measurable
  have he : xi K p ⁻¹' Iic a = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro ω hω
    exact (not_le_of_gt ha) ((gauge_nonneg _).trans (show xi K p ω ≤ a from hω))
  rw [he]
  exact MeasurableSet.empty

theorem xi_off (hk : PR.Solid K) (h₀ : 0∈interior K) (hp : p∈K) :
    ∀ᵐ ω ∂σ n, nu K 0 ω p ≠ 1 → xi K p ω=1 := by
  filter_upwards [normal_ae (prof hk h₀)] with ω hn
  have h : nu K 0 ω ∈ bodyPolar K ∧ nu K 0 ω (point K ω)=1 := by
    rw [show nu K 0 ω=normal (prof hk h₀) ω from dif_pos ⟨hk,h₀⟩]
    have h' : normal (prof hk h₀) ω ∈ bodyPolar (center K 0) ∧
        normal (prof hk h₀) ω (point (center K 0) ω)=1 := by
      rw [point,map_smul,smul_eq_mul]
      exact hn.1
    rwa [OP.center_id] at h'
  intro hne
  obtain ⟨ha,y,hy,he⟩ := gauge_cut hk (point_mem hk h₀ ω) p
  change xi K p ω ∈ Icc (0:ℝ) 1 at ha
  change cut p (xi K p ω) y = point K ω at he
  apply ha.2.eq_or_lt.resolve_right
  intro hlt
  have hp' := mul_lt_mul_of_pos_left (lt_of_le_of_ne (h.1 _ hp) hne) (sub_pos.mpr hlt)
  have hy' := mul_le_mul_of_nonneg_left (h.1 _ hy) ha.1
  have he' := congrArg (nu K 0 ω) he
  rw [cut,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h.2] at he'
  linarith
end Planar.IBF
