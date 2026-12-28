import MTCommon
import SLDerivative
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}

def rd (R : ℝ → ℝ) (x : ℝ) := -derivWithin (-R) (Ioi x) x

theorem Adm.rd_anti (h : Adm I R) (hd : Dom I) : AntitoneOn (rd R) I := by
  have hc : ConvexOn ℝ I (-R) := h.conc.neg
  intro x hx y hy he
  exact neg_le_neg (hc.monotoneOn_rightDeriv (hd.isOpen.interior_eq.symm ▸ hx)
    (hd.isOpen.interior_eq.symm ▸ hy) he)

theorem Adm.rd_nn (h : Adm I R) (hd : Dom I) (hx : x ∈ I) : 0 ≤ rd R x := by
  have hc : ConvexOn ℝ I (-R) := h.conc.neg
  obtain ⟨y,hy,hxy⟩ := hd.lt hx
  apply neg_nonneg.mpr
  apply (hc.rightDeriv_le_slope_of_mem_interior (by rwa [hd.isOpen.interior_eq] : x ∈ interior I)
    hy hxy).trans
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg_le_neg (h.mono hx hy hxy.le)))
    (sub_nonneg.mpr hxy.le)

theorem Adm.rd_local (h : Adm I R) (hd : Dom I) (hx : 0 < x) (hy : y ∈ I) (hxy : x ≤ y) :
    IntegrableOn (rd R) (Ioc x y) ∧ (∫ t in Ioc x y, rd R t) = R y - R x := by
  have hc : ConvexOn ℝ I (-R) := h.conc.neg
  have hi : Icc x y ⊆ I := fun t ht => hd.lower hy (hx.trans_le ht.1) ht.2
  have he : IntervalIntegrable (rd R) volume x y :=
    ((h.rd_anti hd).mono (by rw [uIcc_of_le hxy];exact hi)).intervalIntegrable
  refine ⟨he.1,?_⟩
  rw [← intervalIntegral.integral_of_le hxy]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy ((h.cont hd).mono hi) _ he
  intro t ht
  have hh := hc.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rw [hd.isOpen.interior_eq]; exact hi (Ioo_subset_Icc_self ht) : t ∈ interior I)
  simpa only [Pi.neg_apply,neg_neg,rd] using hh.neg

end Planar.MT
