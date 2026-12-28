import XTTest

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref

variable {W f g : ℝ → ℝ} {ε y z : ℝ} {μ ν : Measure ℝ}

def surplus (f g : ℝ → ℝ) (y : ℝ) := max (f y-g y) 0

def residual (W f g : ℝ → ℝ) (p : ℝ × ℝ) := |pair W f p-pair W g p|

theorem surplus_int (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (surplus f g) μ :=
  (hf.sub hg).sup (integrable_zero _ _ _)

theorem test_estimate (hε : 0<ε) (hy : 0≤W y) (hz : 0≤W z) (hf : 0≤f z) :
    (surplus f g y-ε*W y)*test W g ε z ≤ residual W f g (y,z) := by
  unfold residual
  rcases (test_nn hz g ε).eq_or_lt with h|h
  · rw [←h,mul_zero]
    exact abs_nonneg _
  by_cases h₀ : surplus f g y≤ε*W y
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₀) h.le).trans (abs_nonneg _)
  have h' : ε*W y<surplus f g y := not_le.mp h₀
  have he := (lt_max_iff.mp h').resolve_right (not_lt.mpr (mul_nonneg hε.le hy))
  have hu : g z<ε*W z :=
    sub_pos.mp ((lt_max_iff.mp (lt_min_iff.mp h).2).resolve_right (lt_irrefl _))
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr h'.le)).trans ?_
  refine le_trans ?_ (le_abs_self _)
  rw [surplus,max_eq_left ((mul_nonneg hε.le hy).trans he.le)]
  simp only [pair]
  linarith only [mul_le_mul_of_nonneg_left hu.le hy,mul_nonneg hy hf]

theorem test_integral [SFinite μ] [SFinite ν] (hε : 0<ε)
    (hw : Integrable W μ) (hw' : Integrable W ν) (hf : Integrable f μ)
    (hf' : Integrable f ν) (hg : Integrable g μ) (hg' : Integrable g ν)
    (hW : ∀ᵐ y ∂μ, 0≤W y) (hW' : ∀ᵐ z ∂ν, 0≤W z) (hF : ∀ᵐ z ∂ν, 0≤f z) :
    ((∫ y, surplus f g y ∂μ)-ε*(∫ y, W y ∂μ))*(∫ z, test W g ε z ∂ν) ≤
      ∫ p, residual W f g p ∂μ.prod ν := by
  have hi : Integrable (fun y => surplus f g y-ε*W y) μ :=
    (surplus_int hf hg).sub (hw.const_mul ε)
  have hj : Integrable (residual W f g) (μ.prod ν) :=
    (((hf.mul_prod hw').add (hw.mul_prod hf')).sub
      ((hg.mul_prod hw').add (hw.mul_prod hg'))).abs
  rw [←integral_const_mul ε,←integral_sub (surplus_int hf hg) (hw.const_mul ε),
    ←integral_prod_mul]
  refine integral_mono_ae (hi.mul_prod (test_int hw' hg' ε)) hj ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW,
    Measure.quasiMeasurePreserving_snd.ae hW',Measure.quasiMeasurePreserving_snd.ae hF]
    with p hy hz hf
  exact test_estimate hε hy hz hf

theorem residual_symm [SFinite μ] [SFinite ν] (W f g : ℝ → ℝ) :
    (∫ p, residual W f g p ∂ν.prod μ) = ∫ p, residual W f g p ∂μ.prod ν := by
  rw [←integral_prod_swap (residual W f g) (μ:=μ) (ν:=ν)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [residual,pair,Prod.fst_swap,Prod.snd_swap]
  congr 1
  ring

theorem error_eq (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ y, |f y-g y| ∂μ) = 2*(∫ y, surplus f g y ∂μ)-((∫ y, f y ∂μ)-(∫ y, g y ∂μ)) := by
  have hi : Integrable (fun y => f y-g y) μ := hf.sub hg
  rw [←integral_const_mul,←integral_sub hf hg,
    ←integral_sub ((surplus_int hf hg).const_mul 2) hi]
  apply integral_congr_ae
  filter_upwards with y
  rcases le_total (f y) (g y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),surplus,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),surplus,max_eq_left (sub_nonneg.mpr h)]
  ring

end Planar.XT
