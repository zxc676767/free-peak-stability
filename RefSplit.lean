import CenterModel

/-! Separate the final cube coordinate. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open Center

local instance unit_prob : IsProbabilityMeasure unitM := by
  constructor
  simp [unitM,Real.volume_Ioo]

def U (r t : ℝ) := -Real.log t / r

theorem split_cube (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) :
    (∫ x, φ (W (n+1) s x) ∂cube (n+1)) =
    ∫ z, φ (W n s z.2 + U (1+((n:ℝ)+1)*s) z.1) ∂unitM.prod (cube n) := by
  rw [cube, ← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => unitM) (Fin.last n)).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_last, Fin.sum_univ_castSucc,W,cast_eq,Fin.snoc_castSucc, Fin.snoc_last,rate,
    Fin.val_last,U,cube]
  rfl

theorem split_integrable (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) :
    Integrable (fun x => φ (W (n+1) s x)) (cube (n+1)) ↔
      Integrable (fun z => φ (W n s z.2 + U (1+((n:ℝ)+1)*s) z.1)) (unitM.prod (cube n)) := by
  rw [cube, ← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => unitM) (Fin.last n)).symm).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  simp only [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_last, Fin.sum_univ_castSucc,W,cast_eq,Fin.snoc_castSucc,
    Fin.snoc_last,rate,Fin.val_last,U,cube]
  rfl

end Planar.Ref
