import TSNear
import TCWeight

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA
def peak (n : ℕ) (s : ℝ) := P n s (center n s)

def numerator (n : ℕ) (s : ℝ) :=
  head n s (scale n s)*(1-head n s (scale n s)-peak n s)
def denominator (n : ℕ) (s : ℝ) :=
  cost n s (scale n s) / tau n s + (shift n s-(tau n s)⁻¹)*peak n s

theorem lower_bound (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    numerator n s ≤ scaled n s * denominator n s := by
  have hp := tau_pos hn hs
  have ht := scale_mem hn hs
  let a := scale n s
  let w := weight s
  let I := interval s
  have hc : Ref.T s (center n s) = a := T_time ht
  have he := TF.lower_lift hn hs (center_pos hn hs)
  dsimp only at he
  rw [hc] at he
  have heq : peak n s = TF.T I n w a * Real.exp (-center n s) := by
    rw [peak,P,hc]
  have hd : tau n s * denominator n s =
      TF.d I n w (time s) (TF.U I n w a) * TF.F I n w a := by
    rw [he.2.1,denominator,heq]
    change tau n s*(cost n s a / tau n s+(shift n s-_)*_) = cost n s a + _
    rw [shift]
    unfold w I
    field_simp
  rw [scaled,mul_comm (tau n s),mul_assoc,hd]
  have hd' : 0 ≤ TF.d I n w (time s) (TF.U I n w a) * TF.F I n w a := by
    refine mul_nonneg ((model hn hs).d_pos (mem_insert_of_mem _ ht)).le ?_
    rw [he.1]
    exact add_nonneg ((model hn hs).headMass_bounds a).1
      (mul_nonneg (div_nonneg (pow_nonneg ht.1.le _) (model hn hs).J_pos.le) (Real.exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right (quot_le hn hs (mem_insert_of_mem _ ht)) hd')
  rw [he.2.1,numerator,heq]
  exact he.2.2

end Planar.TS
