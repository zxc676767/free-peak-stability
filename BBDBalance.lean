import NKBalance
import NLTV
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref BL HI HG JGTV
variable {n : ℕ} {s a r δ c y : ℝ} {W : Set (Space n)} {p : Space n}
  {f g : Space n → ℝ}

/-- One-sided level discrepancy, weighted by the common height variable. -/
def fee (U V : ℝ → Set (Space n)) (y : ℝ) :=
  Real.exp (-y)*volume.real (U y \ V y)

theorem normalized (ha : 0<a) (hr : 0<r) (hf : Law s f) (hg : Law s g) :
    2*tv f g ≤ (∫ y, scaled a r f g y) + |1-r| := by
  have h₁ : Integrable (fun x => f x-r*g x) := hf.integrable.sub (hg.integrable.const_mul r)
  have h₂ : Integrable (fun x => |r-1| * g x) := hg.integrable.const_mul _
  have h : (∫ x, |f x-g x|) ≤ ∫ x, |f x-r*g x| + |r-1| * g x := by
    apply integral_mono ((hf.integrable.sub hg.integrable).abs) (h₁.abs.add h₂)
    intro x
    have hy := abs_sub_le (f x) (r*g x) (g x)
    rw [show r*g x-g x=(r-1)*g x by ring,abs_mul,abs_of_nonneg (hg.nonneg x)] at hy
    exact hy
  rw [integral_add h₁.abs h₂,integral_const_mul,hg.mass,mul_one,abs_sub_comm] at h
  rw [tv]
  linarith only [h,NL.scale_height ha hr hf hg]

theorem fee_bound (ha : 0<a) (hr : 0<r) (hf : Law s f) (hg : Law s g) :
    let U := slice f a
    let V := slice g (a/r)
    Integrable (fee U V) ∧ Integrable (fee V U) ∧
      tv f g ≤ a * max (∫ y, fee U V y) (∫ y, fee V U y) := by
  intro U V
  have hh := div_pos ha hr
  obtain ⟨hi,he⟩ := NK.layer_mass_eq ha hf
  obtain ⟨hj,hj'⟩ := NK.layer_mass_eq hh hg
  let L := fun y => volume.real (U y) * (a * Real.exp (-y)) -
    r * (volume.real (V y) * (a/r * Real.exp (-y)))
  have hL : Integrable L := hi.sub (hj.const_mul _)
  have hw : (∫ y, L y) = 1-r := by
    unfold L U V
    rw [integral_sub hi (hj.const_mul _),integral_const_mul,he,hj',mul_one]
  have hl : L = fun y => a*(fee U V y-fee V U y) := by
    funext y
    have hU : IsCompact (U y) := hf.compact_ge (mul_pos ha (Real.exp_pos _))
    have hV : IsCompact (V y) := hg.compact_ge (mul_pos hh (Real.exp_pos _))
    have h₁ := measureReal_diff_add_inter (μ:=volume) hV.measurableSet hU.measure_lt_top.ne
    have h₂ := measureReal_diff_add_inter (μ:=volume) hU.measurableSet hV.measure_lt_top.ne
    rw [inter_comm (V y) (U y)] at h₂
    have h₃ : r*(a/r*Real.exp (-y))=a*Real.exp (-y) := by
      rw [←mul_assoc,mul_div_cancel₀ _ hr.ne']
    unfold L fee
    rw [mul_left_comm r,h₃,←h₁,←h₂]
    ring
  have hs := (scaled_tv ha hr hf hg).1
  have hx : scaled a r f g = fun y => a*(fee U V y+fee V U y) := by
    funext y
    rw [scaled_slice ha hr hf hg]
    unfold delta fee U V
    ring
  have hu : Integrable (fee U V) := by
    apply ((hs.add hL).div_const (2*a)).congr
    filter_upwards with y
    rw [hl,hx,Pi.add_apply]
    exact (div_eq_iff (by positivity : 2*a≠0)).mpr (by ring)
  have hv : Integrable (fee V U) := by
    apply ((hs.sub hL).div_const (2*a)).congr
    filter_upwards with y
    rw [hl,hx,Pi.sub_apply]
    exact (div_eq_iff (by positivity : 2*a≠0)).mpr (by ring)
  refine ⟨hu,hv,?_⟩
  have hn := normalized ha hr hf hg
  rw [hx,integral_const_mul,integral_add hu hv,←hw,hl,integral_const_mul,
    integral_sub hu hv,abs_mul,abs_of_pos ha] at hn
  rcases le_total (∫ y, fee U V y) (∫ y, fee V U y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
    rw [max_eq_right h]
    linarith only [hn]
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hn
  rw [max_eq_left h]
  linarith only [hn]

end Planar.BBD

