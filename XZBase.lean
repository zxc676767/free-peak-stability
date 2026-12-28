import XYBase

noncomputable section
open Set Filter Real
open scoped Topology
namespace Planar.XZ
variable {x y r a : ℝ}

def P (x : ℝ) := 5*x^4 + 6*x^3 + 15*x^2 + 6*x + 5
def W (x : ℝ) := 3*x^4 + 25*x^3 + 18*x^2 + 25*x + 3
def R (x : ℝ) := 15*x^6 - 64*x^5 - 50*x^3 - 64*x + 15

def H (x : ℝ) := log x - (x^2-1)*W x/(4*x*P x)
def G (x : ℝ) := log (P x/(5*x^4)) - 4*log x/(x^2-1)

theorem P_pos (hx : 0<x) : 0<P x := by unfold P; positivity

theorem P_deriv (x : ℝ) : HasDerivAt P (20*x^3 + 18*x^2 + 30*x + 6) x := by
  have h := hasDerivAt_id' x
  convert (((((h.pow 4).const_mul 5).add ((h.pow 3).const_mul 6)).add
    ((h.pow 2).const_mul 15)).add (h.const_mul 6)).add_const 5 using 1
  norm_num
  ring

theorem W_deriv (x : ℝ) : HasDerivAt W (12*x^3 + 75*x^2 + 36*x + 25) x := by
  have h := hasDerivAt_id' x
  convert (((((h.pow 4).const_mul 3).add ((h.pow 3).const_mul 25)).add
    ((h.pow 2).const_mul 18)).add (h.const_mul 25)).add_const 3 using 1
  norm_num
  ring

theorem R_deriv (x : ℝ) : HasDerivAt R (90*x^5 - 320*x^4 - 150*x^2 - 64) x := by
  have h := hasDerivAt_id' x
  convert (((((h.pow 6).const_mul 15).sub ((h.pow 5).const_mul 64)).sub
    ((h.pow 3).const_mul 50)).sub (h.const_mul 64)).add_const 15 using 1
  norm_num
  ring

theorem ratio_deriv (hx : 0<x) :
    HasDerivAt (fun t => R t/t^6) ((64*x^5 + 150*x^3 + 320*x - 90)/x^7) x := by
  convert (R_deriv x).div ((hasDerivAt_id' x).pow 6) (by positivity) using 1
  unfold R
  field_simp
  ring

theorem ratio_mono : MonotoneOn (fun t => R t/t^6) (Ici 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t ht => (ratio_deriv (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
    (fun t ht => (ratio_deriv (zero_lt_one.trans_le (interior_subset ht))).hasDerivWithinAt)
  intro t ht
  have ht' : 1≤t := interior_subset ht
  have ht₀ : 0<t := zero_lt_one.trans_le ht'
  apply div_nonneg _ (by positivity)
  linarith only [ht',pow_pos ht₀ 3,pow_pos ht₀ 5]

end Planar.XZ
