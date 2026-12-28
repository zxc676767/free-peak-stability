import JNSeries

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JN
open HD BP
variable {n j p q x y u z : ℕ} {a b c m d t : ℝ}

def lowTest (n : ℕ) (d a : ℝ) :=
  d*((n-1).factorial:ℝ)*(Real.exp a - S (n-1) a) - a^n
def highTest (n : ℕ) (d c : ℝ) :=
  (c-d)*((n.factorial:ℝ)*S n c) - c^(n+1)

theorem low_root (n : ℕ) (ha : 0 < a) (he : lowTest n d a = 0) :
    d = deficit n a := by
  have hp : ((n-1).factorial:ℝ) ≠ 0 := by positivity
  rw [deficit,HD.F,mul_div_cancel₀ _ hp,eq_div_iff (G_pos _ ha).ne']
  have hg := G_add_H (n-1) ha.le
  rw [H_closed _ ha.le] at hg
  unfold lowTest at he
  rw [eq_sub_of_add_eq hg]
  have ht : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linear_combination Real.exp (-a) * he - d*((n-1).factorial:ℝ)*ht

theorem high_root (n : ℕ) (hc : 0 < c) (he : highTest n d c = 0) :
    d = c-r n c := by
  have hs : 0 < S n c :=
    Finset.sum_pos (fun j _ => by positivity) ⟨0,by simp⟩
  have hr : r n c = c-d := (div_eq_iff (by positivity : (n.factorial:ℝ)*S n c ≠ 0)).mpr (sub_eq_zero.mp he).symm
  rw [hr, sub_sub_cancel]

theorem scaled_low (hn : 0 < n) (x z : ℕ) :
    (D:ℝ)^n * lowTest n (point z) (point x) =
    z*(den (n-1):ℝ)*Real.exp (point x) - z*(poly x (n-1):ℝ) - (x:ℝ)^n := by
  obtain _|n := n
  · omega
  have hd := posD
  rw [poly_cast,lowTest,Nat.add_sub_cancel,point,point,den,Nat.cast_mul,Nat.cast_pow,
    div_pow,pow_succ,pow_succ]
  field_simp
  ring

theorem scaled_high (n x z : ℕ) :
    (D:ℝ)^(n+1) * highTest n (point z) (point x) =
    x*(poly x n:ℝ) - z*(poly x n:ℝ) - (x:ℝ)^(n+1) := by
  have hd := posD
  rw [poly_cast,highTest,point,point,den,Nat.cast_mul,Nat.cast_pow,div_pow]
  field_simp
  ring

end Planar.JN
