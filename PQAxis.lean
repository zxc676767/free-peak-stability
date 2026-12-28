import PQFold

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PQ
open Dimension NP NJ KY LD LY OD PJ
variable {G : Profile₂} {p q : Dual 2} {a b x y z : Space 2}
  {A B c t r : ℝ} {ω : Dir 2}

theorem axis_cont (q : Dual 2) (x : Space 2) (A B : ℝ) :
    Continuous (PE.axis q x A B) := by unfold PE.axis; fun_prop

private theorem unit_direction (h : a ≠ b) : ∃ q : Dual 2, q (b-a) = 1 := by
  have h₁ := sub_ne_zero.mpr h.symm
  obtain ⟨q,_,hq⟩ := exists_dual_vector ℝ (b-a) h₁
  refine ⟨‖b-a‖⁻¹ • q,?_⟩
  have hq' : q (b-a) = ‖b-a‖ := by simpa using hq
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,hq',inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₁)]

private theorem axis_arc (h : q (b-a) = 1) (c t : ℝ) :
    PE.axis q (arc a b c) (1-c)⁻¹ c⁻¹ (arc a b t) = fold c t := by
  have h₁ : q b - q a = 1 := by rwa [← map_sub]
  have he : q (arc a b t - arc a b c) = t-c := by
    simp only [arc,map_sub,map_add,map_smul,smul_eq_mul]
    rw [show q b = 1+q a by linarith only [h₁]]
    ring
  rw [PE.axis,he,fold]

theorem mass_singleton (hp : p ∈ bodyPolar G.body) (ha : facet G p = {a}) :
    (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) = 0 := by
  have hx : a ∈ facet G p := ha.symm ▸ mem_singleton a
  have hh := cone_arc hx.2 hx.2 {(0:ℝ)} isCompact_singleton
  have he : arc a a '' {(0:ℝ)} = {a} := by simp [arc]
  rw [he,show volume.real ({0} : Set ℝ) = 0 by simp [Measure.real],mul_zero] at hh
  rw [total hp,ha,hh,mul_zero]

/-- A single pair of slopes works for all Borel tests. When x is an
endpoint, the absent side is assigned slope zero. A singleton contributes
zero to both sides for every test. -/
theorem axis_measurable (hp : p ∈ bodyPolar G.body) (hx : x ∈ G.body) (hpx : p x = 1) :
    ∃ (q : Dual 2) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ φ : ℝ → ℝ, Measurable φ →
      (∫ ω : Dir 2, if normal G ω = p then
        (G.r ω)^2*φ (PE.axis q x A B (location G ω)) else 0 ∂σ 2) =
        (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) *
          (∫ t, φ t ∂LB.unit) := by
  obtain ⟨a,b,h⟩ := facet_segment hx hpx
  by_cases h₀ : a=b
  · subst b
    refine ⟨0,0,0,le_rfl,le_rfl,fun φ hf => ?_⟩
    have hm : Measurable (fun y => φ (PE.axis 0 x 0 0 y)) :=
      hf.comp (axis_cont _ _ _ _).measurable
    rw [integral_eq hp h hm,
      mass_singleton hp (by simpa using h : facet G p = {a}),zero_mul,zero_mul]
  obtain ⟨q,hq⟩ := unit_direction h₀
  have hmem : x ∈ arc a b '' Icc (0:ℝ) 1 := by rw [arc_image,← h];exact ⟨hx,hpx⟩
  obtain ⟨c,hc,rfl⟩ := hmem
  refine ⟨q,(1-c)⁻¹,c⁻¹,inv_nonneg.mpr (sub_nonneg.mpr hc.2),inv_nonneg.mpr hc.1,?_⟩
  intro φ hf
  have hm : Measurable (fun y => φ (PE.axis q (arc a b c) (1-c)⁻¹ c⁻¹ y)) :=
    hf.comp (axis_cont _ _ _ _).measurable
  rw [integral_eq hp h hm]
  have he := integral_map (μ:=LB.unit) (fold_cont c).measurable.aemeasurable hf.aestronglyMeasurable
  rw [fold_map hc] at he
  simp_rw [axis_arc hq]
  rw [he]

theorem axis_uniform (hp : p ∈ bodyPolar G.body) (hx : x ∈ G.body) (hpx : p x = 1) :
    ∃ (q : Dual 2) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ φ : ℝ → ℝ, Continuous φ →
      (∫ ω : Dir 2, if normal G ω = p then
        (G.r ω)^2*φ (PE.axis q x A B (location G ω)) else 0 ∂σ 2) =
        (∫ ω : Dir 2, if normal G ω = p then (G.r ω)^2 else 0 ∂σ 2) *
          (∫ t, φ t ∂LB.unit) := by
  obtain ⟨q,A,B,hA,hB,h⟩ := axis_measurable hp hx hpx
  exact ⟨q,A,B,hA,hB,fun φ hf => h φ hf.measurable⟩

end Planar.PQ
