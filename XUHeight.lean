import XUTransfer
import XTResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XU
open Dimension ND NP NJ OQ OR HG BL Ref
variable {n : ℕ} {A B K : Set (Space n)} {x z : Space n}
  {a b c d r t u v s y : ℝ} {f g : Space n → ℝ}

def density (f g : Space n → ℝ) (d y : ℝ) :=
  HI.gap (M f) f g y/(M f*d)

theorem density_nonneg (hf : Law s f) (hd : 0<d) (g : Space n → ℝ) (y : ℝ) :
    0≤density f g d y :=
  div_nonneg (HI.gap_nn ..) (mul_pos hf.M_eq.1 hd).le

theorem density_int (hf : Law s f) (hg : Law s g) (d : ℝ) :
    Integrable (density f g d) :=
  (HI.height_tv hf.M_eq.1 hf hg).1.div_const _

theorem density_ratio (hf : Law s f) (hg : Law s g) (hd : 0<d) (hy : 0<y) :
    density f g d y/(Real.exp (-y)*T s y^n) =
      delta (level f y) (HI.slice g (M f) y) / (d*(T s y)^n) := by
  have ht := T_pos s hy
  have hp := hf.M_eq.1
  rw [density,HI.gap_slice hp hf hg,show HI.slice f (M f) y=level f y from rfl]
  field_simp
  ring

theorem density_tv (hf : Law s f) (hg : Law s g) (hd : 0<d)
    (hc : c≤∫ y in Ioi 0, density f g d y) :
    c*M f/2*d ≤ BL.tv f g := by
  have h := hc.trans (setIntegral_le_integral (density_int hf hg d)
    (Eventually.of_forall (density_nonneg hf hd g)))
  unfold density at h
  rw [integral_div,(HI.height_tv hf.M_eq.1 hf hg).2,le_div_iff₀ (mul_pos hf.M_eq.1 hd)] at h
  linarith only [h]

end Planar.XU
