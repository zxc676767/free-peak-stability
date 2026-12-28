import LDQuantile
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}

namespace Median
def P (x : ℝ) := x^2+3*x+1
def F (x : ℝ) := (x-1)*Real.log (2*P x)-2*x*Real.log x
def G (x : ℝ) := Real.log (2*P x)-2*Real.log x-5*(x+1)/P x
def H (x : ℝ) := (x-1)*(2*x^2+x+2)/(x*P x^2)

theorem dp (x : ℝ) : HasDerivAt P (2*x+3) x := by
  convert ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul 3)).add_const 1)
    using 1
  simp [P]

theorem df (hx : 0<x) : HasDerivAt F (G x) x := by
  have hp : 0<P x := by unfold P; positivity
  have h := hasDerivAt_id' x
  convert (((h.sub_const 1).mul (((dp x).const_mul 2).log (by positivity))).sub
    ((h.const_mul 2).mul (h.log hx.ne'))) using 1
  unfold G
  field_simp
  unfold P
  ring

theorem dg (hx : 0<x) : HasDerivAt G (H x) x := by
  have hp : 0<P x := by unfold P; positivity
  have h := hasDerivAt_id' x
  convert (((((dp x).const_mul 2).log (by positivity)).sub
    ((h.log hx.ne').const_mul 2)).sub
    (((h.add_const 1).const_mul 5).div (dp x) hp.ne')) using 1
  unfold H
  field_simp
  unfold P
  ring

theorem gpos (hx : 0<x) : 0≤G x := by
  have hl : 0≤G 1 := by
    norm_num [G,P]
    have h : Real.exp 2 ≤ 10 := by
      have h := pow_le_pow_left₀ (by norm_num : 0≤-(1/5:ℝ)+1)
        (Real.add_one_le_exp (-(1/5:ℝ))) 10
      rw [← Real.exp_nat_mul,show (↑(10:ℕ):ℝ)* -(1/5) = -2 by norm_num,Real.exp_neg,
        le_inv_comm₀ (by norm_num) (by positivity)] at h
      exact h.trans (by norm_num)
    linarith only [(Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<10)).mpr h]
  apply le_trans hl
  rcases le_total 1 x with h|h
  · have hm : MonotoneOn G (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=H) (convex_Ici _)
        (fun y hy => (dg (lt_of_lt_of_le zero_lt_one hy)).continuousAt.continuousWithinAt)
        (fun y hy => (dg (lt_of_lt_of_le zero_lt_one (interior_subset hy))).hasDerivWithinAt)
      intro y hy
      have hy' : 1≤y := interior_subset hy
      have : 0<y := lt_of_lt_of_le zero_lt_one hy'
      unfold H
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hy') (by positivity)) (by positivity)
    exact hm (left_mem_Ici) h h
  have hm : AntitoneOn G (Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=H) (convex_Ioc _ _)
      (fun y hy => (dg hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (dg (interior_subset hy).1).hasDerivWithinAt)
    intro y hy
    obtain ⟨h₁,h₂⟩ := show y ∈ Ioc (0:ℝ) 1 from interior_subset hy
    unfold H
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) (by positivity)) (by positivity)
  exact hm ⟨hx,h⟩ ⟨zero_lt_one,le_rfl⟩ h

end Median

end Planar.LB
