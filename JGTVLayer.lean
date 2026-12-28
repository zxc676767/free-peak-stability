import HISlice
import HGCorrected

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- A disposable mass normalization. No regularity of the rescaling is needed. -/
theorem normalize_tv (hf : Law s f) (hg : Law s g) (r : ℝ) :
    tv f g ≤ ∫ x, |f x-r*g x| := by
  have hi : Integrable (fun x => f x-r*g x) := hf.integrable.sub (hg.integrable.const_mul r)
  have hj : Integrable (fun x => |r-1| * g x) := hg.integrable.const_mul _
  have hl : |r-1| ≤ ∫ x, |f x-r*g x| := by
    have he : (∫ x, f x-r*g x) = 1-r := by
      rw [integral_sub hf.integrable (hg.integrable.const_mul _),integral_const_mul,
        hf.mass,hg.mass,mul_one]
    rw [abs_sub_comm,← he]
    exact abs_integral_le_integral_abs
  have h : (∫ x, |f x-g x|) ≤ ∫ x, |f x-r*g x| + |r-1| * g x := by
    apply integral_mono ((hf.integrable.sub hg.integrable).abs) (hi.abs.add hj)
    intro x
    have he := abs_sub_le (f x) (r*g x) (g x)
    rw [show r*g x-g x=(r-1)*g x by ring,abs_mul,abs_of_nonneg (hg.nonneg x)] at he
    exact he
  rw [integral_add hi.abs hj,integral_const_mul,hg.mass] at h
  rw [tv]
  linarith only [h,hl]

/-- Layer discrepancies at a shared height, allowing a nonunit second mass. -/
def scaled (a r : ℝ) (f g : Space n → ℝ) (y : ℝ) :=
  ∫ x, |PR.layer a f (y,x)-r*PR.layer (a/r) g (y,x)|

theorem scaled_tv (ha : 0<a) (hr : 0<r) (hf : Law s f) (hg : Law s g) :
    Integrable (scaled a r f g) ∧ tv f g ≤ ∫ y, scaled a r f g y := by
  have hh := div_pos ha hr
  have hp : Integrable (fun p => |PR.layer a f p-r*PR.layer (a/r) g p|)
      (volume.prod volume) :=
    ((height_prod ha hf).sub ((height_prod hh hg).const_mul r)).abs
  refine ⟨hp.integral_prod_left,(normalize_tv hf hg r).trans ?_⟩
  unfold scaled
  rw [← integral_prod _ hp,integral_prod_symm _ hp]
  refine integral_mono ((hf.integrable.sub (hg.integrable.const_mul _)).abs)
    hp.integral_prod_right ?_
  intro x
  have h₁ := height_fiber ha hf x
  have h₂ := height_fiber hh hg x
  have he : (∫ y, PR.layer a f (y,x)-r*PR.layer (a/r) g (y,x)) = f x-r*g x := by
    rw [integral_sub h₁.1 (h₂.1.const_mul _),integral_const_mul,h₁.2,h₂.2]
  exact (congrArg abs he.symm).le.trans abs_integral_le_integral_abs

end Planar.JGTV
