import JABeta

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem law_add (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2) ((law a).prod (law b)) (law (a+b)) := by
  haveI := beta_prob ha hb
  exact (QP.mp_snd _ _).comp (beta_gamma ha hb)

theorem center_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2) ((center a).prod (center b)) (center (a+b)) := by
  rcases ha.eq_or_lt with rfl|ha
  · rw [center_zero,zero_add,Measure.dirac_prod]
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rcases hb.eq_or_lt with rfl|hb
  · rw [center_zero,add_zero,Measure.prod_dirac]
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hs (x : ℝ) : MeasurePreserving (fun z => z-x) (law x) (center x) :=
    ⟨by fun_prop,rfl⟩
  have h := (hs a).prod (hs b)
  have ht := (hs (a+b)).comp (law_add ha hb)
  refine ⟨by fun_prop,?_⟩
  rw [← h.map_eq,Measure.map_map (by fun_prop) h.measurable,←ht.map_eq]
  congr 1
  ext x
  simp only [Function.comp_apply,Prod.map]
  ring

end Planar.JA
