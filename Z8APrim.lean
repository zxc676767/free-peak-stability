import Z8CCap
import Z8AMean
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension JA CX
set_option maxHeartbeats 1000000
variable {n : ℕ} {f : Space n → ℝ} {a b c d t y u : ℝ}


def efun (a b d u : ℝ) := Real.exp (b + d * ((Real.log u + a)/a))

theorem primD (ha : 0 < a) (hd : 0 < d) (hu : 0 < u) (b : ℝ) :
    HasDerivAt (fun x => x * efun a b d x * (a/(a+d))) (efun a b d u) u := by
  have hh := (((((Real.hasDerivAt_log hu.ne').add_const a).div_const a).const_mul d).const_add b).exp
  convert ((hasDerivAt_id' u).mul hh).mul_const (a/(a+d)) using 1
  unfold efun
  field_simp
  ring

theorem prim (ha : 0 < a) (hd : 0 < d) (hy : 0 ≤ y) (b : ℝ) :
    (∫ u in Ioc (Real.exp (-a)) (Real.exp (a*(y-1))), efun a b d u) =
       Real.exp (b-a) * (Real.exp ((a+d)*y)-1)*(a/(a+d)) := by
  have he : Real.exp (-a) ≤ Real.exp (a*(y-1)) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha.le hy])
  have hi : ∀ x ∈ uIcc (Real.exp (-a)) (Real.exp (a*(y-1))), 0 < x := by
    rw [uIcc_of_le he]
    exact fun _ hx => (Real.exp_pos _).trans_le hx.1
  have hc : ContinuousOn (efun a b d) (uIcc (Real.exp (-a)) (Real.exp (a*(y-1)))) := by
    intro x hx
    have hu := (hi x hx).ne'
    apply ContinuousAt.continuousWithinAt
    unfold efun
    fun_prop (disch := exact hu)
  rw [← intervalIntegral.integral_of_le he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => primD ha hd (hi x hx) b)
      hc.intervalIntegrable]
  have e : (a*(y-1)+a)/a = y := by field_simp; ring
  simp only [efun,Real.log_exp,e,neg_add_cancel,zero_div,mul_zero,add_zero,
    ← Real.exp_add]
  rw [show a*(y-1)+(b+d*y)=b-a+(a+d)*y by ring,show -a+b=b-a by ring,Real.exp_add (b-a)]
  ring

end Planar.Z8A