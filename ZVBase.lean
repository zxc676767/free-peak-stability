import JGTVGauge
import NLTV
import ZUBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Dimension ND Ref BP BL HG HI JGTV
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}
  {z : Space n} {W : Set (Space n)} {H : ℝ → Set (Space n)}

theorem repair (hf : Law s f) (hg : Law s g) (r : ℝ) :
    2*tv f g ≤ (∫ x, |f x-r*g x|) + |1-r| := by
  have hi : Integrable (fun x => f x-r*g x) := hf.integrable.sub (hg.integrable.const_mul r)
  have hj : Integrable (fun x => |r-1| * g x) := hg.integrable.const_mul _
  have h : (∫ x, |f x-g x|) ≤ ∫ x, |f x-r*g x| + |r-1| * g x := by
    apply integral_mono ((hf.integrable.sub hg.integrable).abs) (hi.abs.add hj)
    intro x
    have he := abs_sub_le (f x) (r*g x) (g x)
    rw [show r*g x-g x=(r-1)*g x by ring,abs_mul,abs_of_nonneg (hg.nonneg x)] at he
    exact he
  rw [integral_add hi.abs hj,integral_const_mul,hg.mass] at h
  rw [tv]
  rw [abs_sub_comm 1]
  linarith only [h]


theorem mass (ha : 0<a) (hf : Law s f) :
    Integrable (fun y => Real.exp (-y)*volume.real (slice f a y)) ∧
    a*(∫ y, Real.exp (-y)*volume.real (slice f a y))=1 := by
  have hp := height_prod ha hf
  have he : (fun y => ∫ x, PR.layer a f (y,x)) =
      fun y => a*(Real.exp (-y)*volume.real (slice f a y)) := by
    funext y
    have hc : IsCompact (slice f a y) := hf.compact_ge (mul_pos ha (Real.exp_pos _))
    change (∫ x, (slice f a y).indicator (fun _ => a*Real.exp (-y)) x) = _
    rw [integral_indicator_const _ hc.measurableSet,smul_eq_mul]; ring
  have hi := hp.integral_prod_left
  rw [he] at hi
  refine ⟨?_,?_⟩
  · simpa only [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] using hi.const_mul a⁻¹
  rw [← integral_const_mul,← he,← integral_prod _ hp,integral_prod_symm _ hp]
  simp only [(height_fiber ha hf _).2,hf.mass]

def loss (f : Space n → ℝ) (H : ℝ → Set (Space n)) (y : ℝ) :=
  Real.exp (-y)*delta (level f y) (H y)
def diff (f : Space n → ℝ) (H : ℝ → Set (Space n)) (y : ℝ) :=
  Real.exp (-y)*(volume.real (level f y)-volume.real (H y))

theorem whole (hf : Law s f) (hg : Law s g) (hr : 0<r) :
    let U := slice g (M f/r)
    Integrable (loss f U) ∧ Integrable (diff f U) ∧
    2*tv f g ≤ M f*((∫ y, loss f U y)+|∫ y, diff f U y|) := by
  intro U
  have ha := hf.M_eq.1
  have he : scaled (M f) r f g = fun y => M f*loss f U y := by
    funext y
    rw [scaled_slice ha hr hf hg]
    change delta (level f y) (U y)*(M f*Real.exp (-y))=_
    unfold loss;ring
  have hi := (scaled_tv ha hr hf hg).1
  rw [he] at hi
  obtain ⟨hl,hl'⟩ := mass ha hf
  obtain ⟨hm,hm'⟩ := mass (div_pos ha hr) hg
  have hD : diff f U = fun y => Real.exp (-y)*volume.real (slice f (M f) y)-
      Real.exp (-y)*volume.real (slice g (M f/r) y) := by
    funext y; unfold diff;rw [mul_sub];rfl
  refine ⟨?_,hD.symm ▸ hl.sub hm,?_⟩
  · simpa only [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] using hi.const_mul (M f)⁻¹
  have hs := NL.scale_height ha hr hf hg
  rw [he,integral_const_mul] at hs
  have hs' : M f*(∫ y, diff f U y)=1-r := by
    rw [hD,integral_sub hl hm,mul_sub,hl']
    rw [div_mul_eq_mul_div] at hm'
    exact congrArg (1 - ·) ((div_eq_iff hr.ne').mp hm' |>.trans (one_mul r))
  rw [mul_add,← show |M f*(∫ y, diff f U y)|=M f*|∫ y, diff f U y| by rw [abs_mul,abs_of_pos ha],hs']
  exact (repair hf hg r).trans (add_le_add hs le_rfl)

end Planar.ZV
