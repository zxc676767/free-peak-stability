import QECond
import QEGamma

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


theorem total_error {P : Measure ℝ} [IsProbabilityMeasure P]
    (hi : Integrable (fun t : ℝ => t^2) P)
    (hn : 0 < n) (hL : 0 < L) (c t : ℝ) :
    |(law P n).real {ω | obs c L ω ≤ t} - ∫ y, smooth n c L t y ∂CX.noise| ≤
      QG.constant/Real.sqrt (n:ℝ) + (∫ x, |x| ∂P)/Real.sqrt (n:ℝ)/TG.K := by
  let S := {ω | obs c L ω ≤ t}
  let d := fun x : ℝ => QG.constant/Real.sqrt (n:ℝ) + |x|/Real.sqrt (n:ℝ)/TG.K
  let m := ∫ y, smooth n c L t y ∂CX.noise
  have hm : MeasurableSet S := measurableSet_le (obs_cont c L).measurable measurable_const
  have hx : Integrable (fun x : ℝ => |x|) P := (CX.unlift_first measurable_id hi).abs
  have hd : Integrable d P := (integrable_const _).add ((hx.div_const _).div_const _)
  have hh := conditional_error (ν:=CX.noise.prod (gamma n)) hm (integrable_const m) hd
  have he : ∀ x : ℝ, |(CX.noise.prod (gamma n)).real (Prod.mk x ⁻¹' S) - m| ≤ d x := by
    intro x
    have h := conditional_error (ν:=gamma n) (measurable_prodMk_left hm)
      (smooth_int n c L t) (integrable_const (d x)) (conditional_gamma hn hL t c x)
    rw [integral_const,measureReal_univ_eq_one,one_smul] at h
    exact h
  specialize hh he
  unfold d at hh
  rw [integral_const,measureReal_univ_eq_one,one_smul,
    integral_add (integrable_const _) ((hx.div_const _).div_const _),
    integral_const,measureReal_univ_eq_one,one_smul,integral_div,integral_div] at hh
  exact hh

end Planar.QE
