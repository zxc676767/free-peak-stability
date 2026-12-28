import BPBase
import BLTail

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

def tv (f g : Space n → ℝ) := (∫ x, |f x - g x|) / 2

theorem tv_le (hf : Law s f) (hg : Law s g) : tv f g ≤ 1 := by
  have he := integral_mono (hf.integrable.sub hg.integrable).abs
    (hf.integrable.add hg.integrable) (show (fun x => |f x - g x|) ≤ fun x => f x + g x by
      intro x
      change |f x - g x| ≤ f x + g x
      exact abs_le.mpr ⟨by linarith [hf.nonneg x],by linarith [hg.nonneg x]⟩)
  simp only [Pi.add_apply,Pi.sub_apply] at he
  rw [integral_add hf.integrable hg.integrable,hf.mass,hg.mass] at he
  unfold tv
  linarith only [he]

theorem cap_int (hf : Law s f) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => min (f x) r) := by
  refine hf.integrable.mono' (hf.usc.measurable.min measurable_const).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_min (hf.nonneg x) hr)]
  exact min_le_left _ _

/-- A one-sided discrepancy at any threshold already lower bounds total variation. -/
theorem projection (hf : Law s f) (hg : Law s g) (he : M f = M g) (t : ℝ) :
    survival g t - survival f t ≤ tv f g := by
  rw [survival_eq hf,survival_eq hg,he,tv]
  let r := M g * Real.exp (-t)
  have hr := (mul_pos hg.M_eq.1 (Real.exp_pos (-t))).le
  have hb (x : Space n) :
      2 * (min (g x) r - min (f x) r) ≤ |f x - g x| + (g x - f x) := by
    rcases le_total (g x) (f x) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [min_le_min h (le_refl r)]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total (f x) r with h'|h'
    · rw [min_eq_left h']
      linarith only [min_le_left (g x) r]
    rw [min_eq_right h',min_eq_right (h'.trans h)]
    linarith
  have h := integral_mono (((cap_int hg hr).sub (cap_int hf hr)).const_mul 2)
    ((hf.integrable.sub hg.integrable).abs.add (hg.integrable.sub hf.integrable)) hb
  have ha : Integrable (fun x => |f x - g x|) volume := (hf.integrable.sub hg.integrable).abs
  have hb' : Integrable (fun x => g x - f x) volume := hg.integrable.sub hf.integrable
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub (cap_int hg hr) (cap_int hf hr),
    integral_add ha hb',
    integral_sub hg.integrable hf.integrable,hf.mass,hg.mass] at h
  linarith only [h]

end Planar.BL
