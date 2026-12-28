import HDLower
import HDRec
import HDSquare

/-! The finite-dimensional formulas for the lower endpoint. -/
noncomputable section
open MeasureTheory Set
namespace Planar.HD
open BP
variable {a : ℝ} {n : ℕ}

theorem low_formula (hn : 0 < n) (ha : 0 < a) :
    (n:ℝ) - avg n (BP.low 0 a) = deficit n a ∧
    var n (BP.low 0 a) = avg n (BP.low 0 a) -
      (a-avg n (BP.low 0 a)) * ((n:ℝ) - avg n (BP.low 0 a)) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    obtain ⟨hm,hv⟩ := lower_law n ha
    have hg := G_pos n ha
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    rw [hm,hv,deficit,F,Nat.add_sub_cancel,mul_div_cancel₀ _ hf,
      G_succ (n+1) ha.le,G_succ n ha.le,w_exp (n+1),w]
    simp only [Nat.cast_succ]
    constructor <;> field_simp <;> ring

theorem L_one (hn : 0 < n) (ha : 0 < a) : L n 1 a = a - avg n (BP.low 0 a) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have he (x : ℝ) : g n 1 a x = a*w n x - w (n+1) x := by
      rw [g,w_exp];ring
    rw [L,Nat.add_sub_cancel,(lower_law n ha).1]
    simp_rw [he]
    rw [integral_sub ((w_int_G _ _).const_mul _) (w_int_G _ _),integral_const_mul]
    change (a * G n a - G (n+1) a)/G n a = _
    have hp := G_pos n ha
    field_simp

theorem L_variance (hn : 0 < n) (ha : 0 < a) :
    var n (BP.low 0 a) = L n 2 a - (L n 1 a)^2 := by
  rw [L_one hn ha]
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have he (x : ℝ) : g n 2 a x = w n x * (x-a)^2 := by unfold g; ring
    rw [L,Nat.add_sub_cancel,(lower_law n ha).1,(lower_law n ha).2]
    simp_rw [he]
    rw [(centered_exact (fun k => w_int_G k a) _ _).2]
    have hp := G_pos n ha
    change _ = (G (n+2) a - 2*a * G (n+1) a + a^2 * G n a)/G n a - _
    field_simp
    ring

theorem low_nonneg (hn : 0 < n) (ha : 0 < a) : 0 ≤ var n (BP.low 0 a) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    rw [(lower_law n ha).2]
    exact w_variance (fun k => w_int_G k a) measurableSet_Ioc Ioc_subset_Ioi_self (G_pos n ha)

theorem low_second (hn : 0 < n) (ha : 0 < a) :
    G (n+1) a / G (n-1) a = ((n:ℝ)+1)*avg n (BP.low 0 a) - a*deficit n a := by
  have hv : var n (BP.low 0 a) = G (n+1) a / G (n-1) a - (avg n (BP.low 0 a))^2 := by
    cases n with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n => rw [(lower_law n ha).1,(lower_law n ha).2,Nat.add_sub_cancel]
  rw [← (low_formula hn ha).1]
  linarith only [hv,(low_formula hn ha).2]

end Planar.HD
