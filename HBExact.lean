import HBFamily
import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HB
open Dimension ND BP BL Ref
variable {n m : ℕ} {s a b c u v t y p : ℝ} {x : Space (m+1)}

open FG Center

def raw (m : ℕ) (s c : ℝ) (i : ℕ) := FG.J (m+1) s i + c*FG.J m s i

theorem count (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (c : ℝ) {i : ℕ} (hi : i ≤ 2) :
    BP.moment 1 (fun y => (T s y+c)*(T s y)^m) i = raw m s c i := by
  have he (y : ℝ) : Real.exp (-y)*((T s y+c)*(T s y)^m)^1*y^i =
      Real.exp (-y)*(T s y)^(m+1)*y^i + c*(Real.exp (-y)*(T s y)^m*y^i) := by
    rw [pow_succ (T s y) m];ring
  simp_rw [BP.moment,he]
  rw [integral_add (ref_int hs hi) ((ref_int (smaller hs (Nat.le_succ m)) hi).const_mul c),
    integral_const_mul]
  rfl

theorem vgap_eq (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (hc : 0 ≤ c) :
    V.errorV s (lawFn m s c) = FG.vgap (m+1) s (raw m s c) := by
  obtain ⟨hf,_,hl⟩ := law hs hc
  have hv (y : ℝ) (hy : 0 < y) :
      volume.real (level (lawFn m s c) y) = 1*((T s y+c)*(T s y)^m) := by
    rw [hl _ hy,box_vol _ hc (T_pos s hy).le,one_mul]
  rw [(volume_rules (P:=fun y => (T s y+c)*(T s y)^m) (Nat.succ_pos m) hs hf hv).2]
  simp only [vgap,count hs c (le_refl 2),count hs c (Nat.zero_le 2),count hs c (by decide : 1 ≤ 2)]

theorem raw_D (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (c : ℝ) :
    D (m+1) s (raw m s c) = c*((1/(1+((m+1:ℕ):ℝ)*s))*FG.J m s 0) := by
  have hp := smaller hs (Nat.le_succ m)
  have he : D (m+1) s (raw m s c) = D (m+1) s (FG.J (m+1) s) + c*D (m+1) s (FG.J m s) := by
    unfold raw D
    ring
  rw [he,D_J hs,D_J hp,mu_succ m,Nat.cast_succ]
  ring

theorem raw_Q (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (c : ℝ) :
    Q (m+1) s (raw m s c) = 0 := by
  have hp := smaller hs (Nat.le_succ m)
  have he : Q (m+1) s (raw m s c) = Q (m+1) s (FG.J (m+1) s) + c*Q (m+1) s (FG.J m s) := by
    unfold raw Q
    ring
  rw [he,Q_J hs,Q_J hp,mu_succ m,sigma2_succ m]
  simp only [Nat.cast_succ,← one_div_pow,one_pow]
  ring

theorem exact_gap (hs : 0 < 1 + ((m+1:ℕ):ℝ)*s) (hc : 0 ≤ c) :
    V.errorV s (lawFn m s c) = (c / (((m+1:ℕ):ℝ)+(1+((m+1:ℕ):ℝ)*s)*c))^2 := by
  have h₀ : 0 < raw m s c 0 := mass_pos hs hc
  rw [vgap_eq hs hc,FG.identity _ _ _ h₀.ne',raw_D hs,raw_Q hs,zero_div,sub_zero]
  apply congrArg (·^2)
  have hn : 0 < ((m+1:ℕ):ℝ) := by positivity
  have ht : 0 < ((m+1:ℕ):ℝ)+(1+((m+1:ℕ):ℝ)*s)*c := add_pos_of_pos_of_nonneg hn (mul_nonneg hs.le hc)
  rw [div_eq_div_iff h₀.ne' ht.ne',raw,J_next hs]
  simp only [Nat.cast_succ] at *
  field_simp
  ring

end Planar.HB
