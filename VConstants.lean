import VBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem coeff_aux (hs : 0 < 1+(n:ℝ)*s) :
    0 ≤ Center.mu n s ∧ sigma2 n s ≤ (Center.mu n s)^2 := by
  induction n with
  | zero => simp [Center.mu,sigma2]
  | succ n ih =>
    obtain ⟨hp,hv⟩ := ih (smaller hs (Nat.le_succ n))
    rw [mu_succ,sigma2_succ]
    rw [Nat.cast_succ] at hs
    have ha := one_div_pos.mpr hs
    rw [show 1/(1+((n:ℝ)+1)*s)^2 = (1/(1+((n:ℝ)+1)*s))^2 by rw [div_pow,one_pow]]
    exact ⟨add_nonneg hp ha.le, by nlinarith only [hv,mul_nonneg hp ha.le]⟩

theorem coeff_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < coeff n s := by
  obtain ⟨hm,hv⟩ := coeff_aux hs
  have hp : 0 < Center.mu n s := by
    unfold Center.mu
    refine Finset.sum_pos (fun j hj => one_div_pos.mpr
      (smaller hs (Finset.mem_Icc.mp hj).2)) ⟨n,Finset.mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  exact div_pos (by nlinarith only [hv,hp]) (mul_pos (by positivity) (mass_pos (T_arc s) hs))

def root (n : ℕ) (x : ℝ) := x ^ (1 / ((n:ℝ)+1))
def constant (n : ℕ) (s : ℝ) := peak n s * coeff n s ^ (-(1/((n:ℝ)+1)))

theorem root_pos (n : ℕ) (hx : 0 < x) : 0 < root n x := Real.rpow_pos_of_pos hx _

theorem root_mono (n : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    root n x ≤ root n y := Real.rpow_le_rpow hx h (by positivity)

theorem root_pow (n : ℕ) (hx : 0 ≤ x) : (root n x)^(n+1) = x := by
  unfold root
  rw [one_div,← Nat.cast_succ]
  exact Real.rpow_inv_natCast_pow hx (Nat.succ_ne_zero _)

theorem root_cont (n : ℕ) : Continuous (root n) :=
  continuous_id'.rpow_const (fun _ => Or.inr (by positivity))

end Planar.V
