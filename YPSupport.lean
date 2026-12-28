import YPBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YP
open Dimension NP NJ OP HG Ref
variable {n : ℕ} {R : Dir n → ℝ} {A W U : Set (Space n)}
  {S H B : ℕ → Set (Space n)} {D : ℕ → ℝ} {d u v c y s : ℝ}
variable {F : Dir n → ℝ}

theorem bounds (hn : 0<n) (_hR : Integrable R (σ n))
    (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W) (hd : 0<d) :
    |up R A W d| ≤ HG.delta W A/d ∧ |down R A W d| ≤ HG.delta W A/d := by
  have hi := radial_int hn ha ha₀ hw hw₀ d
  rw [←radial_abs hn ha ha₀ hw hw₀ hd]
  constructor
  · refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ?_)
    filter_upwards with ω
    split <;> simp
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ?_)
  filter_upwards with ω
  split <;> simp

theorem test (hR : Integrable R (σ n)) (hF : Integrable F (σ n))
    {a b : ℝ} (ha : |a|=1) (hb : |b|=1) (c : ℝ) :
    (a-c)*(∫ ω, pick R F ω ∂σ n)+(b-c)*(∫ ω, skip R F ω ∂σ n) ≤
      (∫ ω, |F ω| ∂σ n) - c*(∫ ω, F ω ∂σ n) := by
  have hh {u : ℝ} (hu : |u|=1) (v : ℝ) : u*v ≤ |v| :=
    (le_abs_self _).trans_eq (by rw [abs_mul,hu,one_mul])
  have hs : a*(∫ ω, pick R F ω ∂σ n)+b*(∫ ω, skip R F ω ∂σ n) ≤ ∫ ω, |F ω| ∂σ n := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add
      ((pick_int hR hF).const_mul _) ((skip_int hR hF).const_mul _)]
    apply integral_mono (( (pick_int hR hF).const_mul _).add
      ((skip_int hR hF).const_mul _)) hF.abs
    intro ω
    simp only [Pi.add_apply,pick,skip]
    split
    · rw [mul_zero,add_zero]; exact hh ha (F ω)
    rw [mul_zero,zero_add]; exact hh hb (F ω)
  rw [←pick_add hR hF]
  linarith only [hs]
  
theorem project (hn : 0<n) (hR : Integrable R (σ n))
    (ha : PR.Solid A) (ha₀ : 0∈interior A)
    (hw : PR.Solid W) (hw₀ : 0∈interior W)
    (hu : PR.Solid U) (hu₀ : 0∈interior U) (hd : 0<d)
    (s c y : ℝ) :
    (YH.sign n s c y-c)*(up R A U d-up R A W d) +
      (-YH.sign n s (-c) y-c)*(down R A U d-down R A W d) ≤
      (HG.delta U W-c*(volume.real U-volume.real W))/d := by
  have hi := radial_int hn ha ha₀ hu hu₀ d
  have hj := radial_int hn ha ha₀ hw hw₀ d
  have he : up R A U d-up R A W d=(∫ ω, pick R (radial W U d) ω ∂σ n) := by
    change (∫ ω, pick R (radial A U d) ω ∂σ n)-(∫ ω, pick R (radial A W d) ω ∂σ n)=_
    rw [←integral_sub (pick_int hR hi) (pick_int hR hj)]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [pick,radial]
    split
    · rw [←sub_div,sub_sub_sub_cancel_right]
    rw [sub_zero]
  have he' : down R A U d-down R A W d=(∫ ω, skip R (radial W U d) ω ∂σ n) := by
    change (∫ ω, skip R (radial A U d) ω ∂σ n)-(∫ ω, skip R (radial A W d) ω ∂σ n)=_
    rw [←integral_sub (skip_int hR hi) (skip_int hR hj)]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [skip,radial]
    split
    · rw [sub_zero]
    rw [←sub_div,sub_sub_sub_cancel_right]
  rw [he,he',sub_div,mul_div_assoc,←radial_abs hn hw hw₀ hu hu₀ hd,
    ←radial_mass hn hw hw₀ hu hu₀ d]
  exact test hR (radial_int hn hw hw₀ hu hu₀ d) (YH.abs_sign n s c y)
    ((abs_neg _).trans (YH.abs_sign n s (-c) y)) c

end Planar.YP
