import BPBase
import CXNoise

/-! Exact lower and upper incomplete gamma integrals for integer shape. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD

def w (n : ℕ) (y : ℝ) := Real.exp (-y) * y^n
def G (n : ℕ) (a : ℝ) := ∫ t in Ioc (0:ℝ) a, w n t
def H (n : ℕ) (a : ℝ) := ∫ t in Ioi a, w n t

def F (n : ℕ) (a : ℝ) := G (n-1) a / ((n-1).factorial:ℝ)
def S (n : ℕ) (c : ℝ) := ∑ j ∈ Finset.range (n+1), c^j / (j.factorial:ℝ)
def r (n : ℕ) (c : ℝ) := c^(n+1) / ((n.factorial:ℝ) * S n c)
def deficit (n : ℕ) (a : ℝ) := a^n * Real.exp (-a) / (((n-1).factorial:ℝ)* F n a)

variable {a c : ℝ} {n : ℕ}

theorem w_cont (n : ℕ) : Continuous (w n) := by unfold w; fun_prop

theorem w_int (n : ℕ) : IntegrableOn (w n) (Ioi (0:ℝ)) :=
  integrableOn_Ici_iff_integrableOn_Ioi.mp
    ((CX.noise_iff (fun u : ℝ => u^n)).mp (CX.noise_int_nat n))

theorem w_int_G (n : ℕ) (a : ℝ) : IntegrableOn (w n) (Ioc 0 a) :=
  (w_int n).mono_set Ioc_subset_Ioi_self

theorem w_int_H (n : ℕ) (ha : 0 ≤ a) : IntegrableOn (w n) (Ioi a) :=
  (w_int n).mono_set (Ioi_subset_Ioi ha)

theorem w_total (n : ℕ) : (∫ t in Ioi (0:ℝ), w n t) = (n.factorial:ℝ) := by
  rw [← CX.noise_nat, CX.noise_int,integral_Ici_eq_integral_Ioi]
  rfl

theorem w_exp (n : ℕ) (y : ℝ) : w (n+1) y = y * w n y := by
  unfold w; rw [pow_succ]; ring

theorem w_deriv (n : ℕ) (y : ℝ) :
    HasDerivAt (w (n+1)) (((n:ℝ)+1)*w n y - w (n+1) y) y := by
  convert ((hasDerivAt_id' y).neg.exp).mul ((hasDerivAt_id' y).pow (n+1)) using 1
  simp only [w,Nat.cast_succ,Nat.add_sub_cancel]
  ring

theorem G_pos (n : ℕ) (ha : 0 < a) : 0 < G n a := by
  have hh : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) a), 0 < w n x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => mul_pos (Real.exp_pos _) (pow_pos hx.1 _)
  apply (integral_pos_iff_support_of_nonneg_ae
    (hh.mono fun _ h => h.le) (w_int_G n a)).mpr
  rw [Measure.restrict_apply' measurableSet_Ioc]
  apply (show 0 < volume (Ioc (0:ℝ) a) by simp [Real.volume_Ioc,ha]).trans_le
  exact measure_mono fun x hx => ⟨(mul_pos (Real.exp_pos (-x)) (pow_pos hx.1 n)).ne',hx⟩

theorem G_add_H (n : ℕ) (ha : 0 ≤ a) : G n a + H n a = (n.factorial:ℝ) := by
  rw [G,H,← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (w_int_G n a) (w_int_H n ha),Ioc_union_Ioi_eq_Ioi ha,w_total]

theorem G_succ (n : ℕ) (ha : 0 ≤ a) :
    G (n+1) a = ((n:ℝ)+1)*G n a - w (n+1) a := by
  have hi : Continuous (fun x => ((n:ℝ)+1)*w n x - w (n+1) x) :=
    (continuous_const.mul (w_cont n)).sub (w_cont _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => w_deriv n x) (hi.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_of_le ha,
    integral_sub ((w_int_G n a).const_mul _) (w_int_G (n+1) a),integral_const_mul,
    show w (n+1) 0 = 0 by simp [w]] at he
  unfold G
  linarith only [he]

theorem H_succ (n : ℕ) (ha : 0 ≤ a) :
    H (n+1) a = ((n:ℝ)+1)*H n a + w (n+1) a := by
  have he := G_add_H (n+1) ha
  rw [G_succ _ ha,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at he
  linear_combination he - ((n:ℝ)+1)*(G_add_H n ha)

theorem H_zero (a : ℝ) : H 0 a = Real.exp (-a) := by
  rw [H]
  simp only [w,pow_zero,mul_one]
  exact integral_exp_neg_Ioi a

theorem H_closed (n : ℕ) (ha : 0 ≤ a) :
    H n a = Real.exp (-a) * ((n.factorial:ℝ)*S n a) := by
  induction n with
  | zero => simp [H_zero,S]
  | succ n ih =>
    rw [H_succ _ ha,ih,S,S,Finset.sum_range_succ _ (n+1),
      mul_add,mul_div_cancel₀ _ (by positivity : ((n+1).factorial:ℝ) ≠ 0)]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,w]
    ring

theorem H_pos (n : ℕ) (ha : 0 < a) : 0 < H n a := by
  rw [H_closed n ha.le]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  refine mul_pos (Real.exp_pos _) (mul_pos hn (Finset.sum_pos ?_ ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩))
  intro j _
  positivity

end Planar.HD
