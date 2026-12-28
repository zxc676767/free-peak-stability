import JYMeanLoss

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center TA
variable {v r : ℕ → ℝ}

theorem ratio_at_mean (h : TS.Reg v) :
    Tendsto (fun n => Real.sqrt (sigma2 n (v n)) * TS.ratio n (v n) (aμ n (v n)))
      atTop (𝓝 (Real.sqrt (Real.pi/8))) := by
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).sub (F_bμ h)).div
    (loss_at_mean h) (by positivity)
  have he : (1-1/2) / Real.sqrt (2/Real.pi) = Real.sqrt (Real.pi/8) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he] at hl
  apply hl.congr
  intro n
  simp only [Pi.div_apply,Pi.sub_apply,TS.ratio,bμ,div_div_eq_mul_div]
  ring

/-- The manuscript's lower-bound construction at the unlifted mean. The
only assumptions are the two growth hypotheses of the asymptotic theorem. -/
theorem mean_cutoff (hv : Tendsto v atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*(1+(n:ℝ)*v n)) atTop atTop) :
    Tendsto (fun n => TL.F n (v n) (aμ n (v n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => TL.loss n (v n) (aμ n (v n)) / Real.sqrt (sigma2 n (v n)))
      atTop (𝓝 (Real.sqrt (2/Real.pi))) ∧
    (∀ᶠ n : ℕ in atTop,
      BP.time (v n) (bμ n (v n)) - mu n (v n) ∈ Icc (0:ℝ) 12) ∧
    Tendsto (fun n => TL.F n (v n) (bμ n (v n))) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => Real.sqrt (sigma2 n (v n))*TS.ratio n (v n) (aμ n (v n)))
      atTop (𝓝 (Real.sqrt (Real.pi/8))) := by
  have h : TS.Reg v := ⟨hv,hg⟩
  exact ⟨F_aμ h,loss_at_mean h,cutoff_bounded_reg h,F_bμ h,ratio_at_mean h⟩

end Planar.JY
