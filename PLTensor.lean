import PLAverage

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.PL
open QP
variable {n : ℕ} {a b C : ℝ}

theorem tensor (H : OneDim) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {f g h : Vec n → ℝ} (hf : Box f) (hg : Box g) (hh : Box h)
    (hc : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫ x, f x)^a * (∫ x, g x)^b ≤ ∫ x, h x := by
  induction n with
  | zero =>
    have he : (volume : Measure (Vec 0)) = Measure.dirac 0 :=
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) _
    rw [he,integral_dirac,integral_dirac,integral_dirac]
    simpa only [smul_zero,add_zero] using hc 0 0
  | succ n ih =>
    rw [← hf.avg_eq,← hg.avg_eq,← hh.avg_eq]
    refine H ha hb hab hf.avg_meas hg.avg_meas hh.avg_meas hf.avg_nonneg hg.avg_nonneg
      hh.avg_nonneg hf.avg_bounded hg.avg_bounded hf.avg_int hg.avg_int hh.avg_int ?_
    intro x y
    apply ih (hf.cut x) (hg.cut y) (hh.cut (a*x+b*y))
    intro z w
    simp only [slice,combine]
    exact hc _ _

end Planar.PL
