import LDTrial

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

/-- The two indicated slopes support the same line restriction at x. -/
def corner (F : E → ℝ) (b : E) (u v : ℝ) : Set E :=
  {x | ∀ t : ℝ, F x + t*u ≤ F (t • b + x) ∧ F x + t*v ≤ F (t • b + x)}

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [MeasurableSpace E] in
theorem corner_closed {F : E → ℝ} (hf : Continuous F) (b : E) (u v : ℝ) :
    IsClosed (corner F b u v) := by
  rw [corner,setOf_forall]
  exact isClosed_iInter fun _ => IsClosed.inter
    (isClosed_le (hf.add continuous_const) (hf.comp (continuous_const.add continuous_id)))
    (isClosed_le (hf.add continuous_const) (hf.comp (continuous_const.add continuous_id)))

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [MeasurableSpace E] in
theorem corner_once (F : E → ℝ) (b x : E) {u v : ℝ} (huv : u<v) :
    Set.Subsingleton {t : ℝ | t • b + x ∈ corner F b u v} := by
  have aux (s t : ℝ) (hs : s • b + x ∈ corner F b u v)
      (ht : t • b + x ∈ corner F b u v) : ¬s<t := by
    intro h
    have h₁ := (hs (t-s)).2
    have h₂ := (ht (s-t)).1
    rw [← add_assoc,← add_smul,sub_add_cancel] at h₁ h₂
    linarith only [h₁,h₂,mul_pos (sub_pos.mpr h) (sub_pos.mpr huv)]
  exact fun s hs t ht => le_antisymm (le_of_not_gt (aux t s ht hs))
    (le_of_not_gt (aux s t hs ht))

omit [Nontrivial E] in
theorem corner_null {F : E → ℝ} (hf : Continuous F) (b : E) {u v : ℝ} (huv : u<v) :
    ∀ᵐ x ∂μ, x ∉ corner F b u v := by
  have hm := (corner_closed hf b u v).measurableSet
  have h (x : E) : ∀ᵐ t : ℝ, t • b + x ∉ corner F b u v := by
    rw [ae_iff]
    simpa using (corner_once F b x huv).measure_zero volume
  have ht : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, t • b + x ∉ corner F b u v :=
    (Measure.ae_ae_comm (by exact (measurable_snd.smul_const b |>.add measurable_fst) hm.compl)).mp
      (Eventually.of_forall h)
  obtain ⟨t,ht⟩ := ht.exists
  have hp := measurePreserving_add_left μ (t • b)
  exact (show ∀ᵐ x ∂μ.map (fun x => t • b + x), x ∉ corner F b u v from
    (ae_map_iff hp.measurable.aemeasurable hm.compl).mpr ht) |>.filter_mono
      (by rw [hp.map_eq])

def Touch (K : Profile μ) (x : E) (p : E →L[ℝ] ℝ) :=
  p ∈ bodyPolar K.body ∧ p x = gauge K.body x

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem below (K : Profile μ) {p : E →L[ℝ] ℝ} (hp : p ∈ bodyPolar K.body)
    (x : E) : p x ≤ gauge K.body x := by
  by_cases hx : x=0
  · simp [hx]
  have hi := mem_interior_iff_mem_nhds.mp K.hi
  have hg := (gauge_pos (absorbent_nhds_zero hi)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr K.hk.isBounded)).mpr hx
  have hy : (gauge K.body x)⁻¹ • x ∈ K.body := by
    apply K.hk.isClosed.closure_subset
    rw [← gauge_le_one_iff_mem_closure K.hc hi,gauge_smul_of_nonneg (inv_nonneg.mpr hg.le),smul_eq_mul,inv_mul_cancel₀ hg.ne']
  have h := hp _ hy
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hg,mul_one] at h
  exact h


omit [Nontrivial E] in
theorem touch_unique (K : Profile μ) :
    ∀ᵐ x ∂μ, ∀ p q, Touch K x p → Touch K x q → p=q := by
  obtain ⟨D,hc,hd⟩ := exists_countable_dense E
  letI := hc.to_subtype
  have h : ∀ᵐ x ∂μ, ∀ b : D, ∀ u v : ℚ, (u:ℝ)<v →
      x ∉ corner (gauge K.body) b.1 u v := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_
    by_cases hu : (u:ℝ)<v
    · exact (corner_null (μ:=μ) (continuous_gauge K.hc
        (mem_interior_iff_mem_nhds.mp K.hi)) b.1 hu).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ hv => (hu hv).elim
  filter_upwards [h] with x hx
  have aux (p q : E →L[ℝ] ℝ) (hp : Touch K x p) (hq : Touch K x q) (b : D) :
      q b.1 ≤ p b.1 := by
    by_contra! hl
    obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hl
    obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hu'
    apply hx b u v hv
    intro t
    have h₁ := below K hp.1 (t • b.1+x)
    have h₂ := below K hq.1 (t • b.1+x)
    rw [map_add,map_smul,smul_eq_mul,hp.2] at h₁
    rw [map_add,map_smul,smul_eq_mul,hq.2] at h₂
    rcases le_total 0 t with h₀|h₀
    · exact ⟨by linarith only [h₂,mul_le_mul_of_nonneg_left hu'.le h₀],
        by linarith only [h₂,mul_le_mul_of_nonneg_left hv'.le h₀]⟩
    exact ⟨by linarith only [h₁,mul_le_mul_of_nonpos_left hu.le h₀],
      by linarith only [h₁,mul_le_mul_of_nonpos_left (hu.trans hv).le h₀]⟩
  intro p q hp hq
  have he : D ⊆ {a | p a=q a} := fun b hb =>
    le_antisymm (aux q p hq hp ⟨b,hb⟩) (aux p q hp hq ⟨b,hb⟩)
  exact ContinuousLinearMap.ext fun b => closure_minimal he
    (isClosed_eq p.continuous q.continuous) (hd b)

end Planar.LD

