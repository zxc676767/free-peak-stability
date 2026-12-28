import YHFee
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


def factor (n : ℕ) (s : ℝ) : ℝ := (((n:ℝ)-1)/n)*(1+s)

def aStar (n : ℕ) (s c : ℝ) := factor n s * YH.a (n-1) (s/(1+s)) c

def priceStar (n : ℕ) (s c : ℝ) := factor n s * YH.price (n-1) (s/(1+s)) c

def bStar (n : ℕ) (s c : ℝ) := YH.b (n-1) (s/(1+s)) c/(1+s)

theorem scale_pos (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : 0<1+s := by
  have h : (1:ℝ)<n := by exact_mod_cast hn
  exact pos_of_mul_pos_right (by linarith only [h,hs] : 0<(n:ℝ)*(1+s)) (by positivity)

theorem factor_pos (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : 0<factor n s :=
  mul_pos (div_pos (sub_pos.mpr (by exact_mod_cast hn)) (by positivity)) (scale_pos hn hs)

theorem reduced_pos (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : 0<1+((n-1:ℕ):ℝ)*(s/(1+s)) := by
  have hp := scale_pos hn hs
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  field_simp
  linarith only [hs]

theorem mean_eq (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    factor n s * YH.q (n-1) (s/(1+s))=YH.q n s := by
  have hp := scale_pos hn hs
  have h : (1:ℝ)<n := by exact_mod_cast hn
  have h₁ : (n:ℝ)-1>0 := by linarith only [h]
  unfold factor YH.q
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  field_simp
  ring

end Planar.ICZ
