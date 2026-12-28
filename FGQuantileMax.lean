import FGQuantileStrict
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {A B : Set Ω} {q : ℝ}

variable {E : ℝ → Set Ω}

theorem QuantileData.bounds (h : QuantileData μ Z E F) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ F x ∧ F x ≤ 1-x := by
  have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hr : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have h₁ : 0 ≤ F (-1) := by rw [h.formula _ hl];simp
  have h₂ : 0 ≤ F 1 := by rw [h.formula _ hr,h.upper];norm_num
  constructor
  · have ha : 0 ≤ (1-x)/2 := by linarith only [hx.2]
    have hb : 0 ≤ (1+x)/2 := by linarith only [hx.1]
    have he := h.strict.concaveOn.2 hl hr ha hb (by ring)
    simp only [smul_eq_mul] at he
    rw [show (1-x)/2*(-1)+(1+x)/2*1=x by ring] at he
    exact (add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)).trans he
  rw [h.formula _ hx]
  linarith only [show μ.real (E x) ≤ 1 from measureReal_le_one]

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {W : Ω' → ℝ} {H : ℝ → Set Ω'}

theorem quantile_maximizer (hf : QuantileData μ Z E F) (hl : QuantileData ν W H L) :
    ∃! c : ℝ, c ∈ Ioo (-1:ℝ) 1 ∧ 0 < objective F L c ∧
      IsMaxOn (objective F L) (Icc (-1:ℝ) 1) c := by
  have ho := objective_strict hf.strict hl.strict
    (fun x hx => (hf.bounds x hx).1) (fun x hx => (hl.bounds x hx).1)
  have h₀ : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hs (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      0 ≤ objective F L x ∧ objective F L x ≤ 1-x ∧ objective F L x ≤ 1+x := by
    refine ⟨le_min (hf.bounds x hx).1 (Real.sqrt_nonneg _),
      (min_le_left _ _).trans (hf.bounds x hx).2,(min_le_right _ _).trans ?_⟩
    obtain ⟨hu,hv⟩ := hf.bounds _ (neg_mem hx)
    obtain ⟨ht,hw⟩ := hl.bounds _ (neg_mem hx)
    have he := Real.sqrt_le_sqrt (mul_le_mul hv hw ht (hu.trans hv))
    rw [← sq,Real.sqrt_sq (hu.trans hv),sub_neg_eq_add] at he
    exact he
  have hp : 0 < objective F L 0 := by
    have h₁ : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    have h₂ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    have h := ho.2 h₁ h₂ (by norm_num) (half_pos one_pos) (half_pos one_pos) (by norm_num)
    norm_num [smul_eq_mul] at h
    linarith only [h,(hs _ h₁).1,(hs _ h₂).1]
  let u := 1-objective F L 0
  have hu : 0 ≤ u := by unfold u;linarith only [(hs _ h₀).2.1]
  have ht : u < 1 := sub_lt_self _ hp
  have hm : Icc (-u) u ⊆ Ioo (-1:ℝ) 1 := fun x hx =>
    ⟨(neg_lt_neg ht).trans_le hx.1,hx.2.trans_lt ht⟩
  have hc := ho.concaveOn.continuousOn_interior
  rw [interior_Icc] at hc
  have hz : 0 ∈ Icc (-u) u := ⟨neg_nonpos.mpr hu,hu⟩
  obtain ⟨c,hc',hmx⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ (hc.mono hm)
  have hge : objective F L 0 ≤ objective F L c := hmx hz
  have hmax : IsMaxOn (objective F L) (Icc (-1:ℝ) 1) c := by
    intro y hy
    by_cases hi : y ∈ Icc (-u) u
    · exact hmx hi
    simp only [mem_Icc,u] at hi
    obtain ⟨_,h₁,h₂⟩ := hs y hy
    change objective F L y ≤ objective F L c
    by_contra! h
    exact hi ⟨by linarith,by linarith⟩
  refine ⟨c,⟨hm hc',hp.trans_le hge,hmax⟩,?_⟩
  rintro d ⟨hd,_,hd'⟩
  exact ho.eq_of_isMaxOn hd' hmax (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self (hm hc'))

end Planar.FG

