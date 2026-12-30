import Z8DNormal
import HDGamma
noncomputable section
open Set
namespace Planar.Z8I
open QC TG
set_option maxHeartbeats 900000
variable {n : ℕ} {a x y : ℝ} {j F : ℤ}

theorem step (n : ℕ) (x : ℝ) :
    HasDerivAt (HD.S n) (HD.S n x - x^n/(n.factorial:ℝ)) x := by
  induction n with
  | zero => rw [show HD.S 0 = fun _ => 1 by ext; simp [HD.S]]; simpa using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    have he : HD.S (n+1) = fun x => HD.S n x+x^(n+1)/((n+1).factorial:ℝ) := by
      ext t
      rw [HD.S, HD.S, Finset.sum_range_succ _ (n+1)]
    rw [he]
    convert ih.add (((hasDerivAt_id' x).pow (n+1)).div_const ((n+1).factorial:ℝ)) using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
    field_simp
    ring

theorem diff (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u => Real.exp (-u)*HD.S n u)
      (-(Real.exp (-x)*x^n/(n.factorial:ℝ))) x := by
  convert (hasDerivAt_id' x).neg.exp.mul (step n x) using 1
  ring

theorem exp_lo (hn : Odd n) (hx : x ≤ 0) : HD.S n x ≤ Real.exp x := by
  obtain ⟨z,hz,h⟩ := TZ.mvt hx (fun t _ => diff n t)
  have hp := mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-z)).le (hn.pow_nonpos hz.2)) (Nat.cast_nonneg (α:=ℝ) n.factorial)))
      (sub_nonneg.mpr hx)
  have he : HD.S n 0 = 1 := by simp [HD.S,Finset.sum_range_succ']
  rw [← h,he,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,sub_nonneg,
    inv_mul_le_iff₀ (Real.exp_pos x),mul_one] at hp
  exact hp

theorem exp_hi (hn : Even n) (hx : x ≤ 0) : Real.exp x ≤ HD.S n x := by
  obtain ⟨z,_,h⟩ := TZ.mvt hx (fun t _ => diff n t)
  have hp := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg
    (mul_nonneg (Real.exp_pos (-z)).le (hn.pow_nonneg z)) (Nat.cast_nonneg (α:=ℝ) n.factorial))) (sub_nonneg.mpr hx)
  have he : HD.S n 0 = 1 := by simp [HD.S,Finset.sum_range_succ']
  rw [← h,he,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,sub_nonpos,
    le_inv_mul_iff₀ (Real.exp_pos x),mul_one] at hp
  exact hp

def term (n : ℕ) (x : ℝ) :=
  (-1:ℝ)^n * x^(2*n+1)/((2*(n:ℝ)+1)*2^n*n.factorial)

def primitive (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range (n+1), term i x

theorem term_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (term n) ((-x^2/2)^n/(n.factorial:ℝ)) x := by
  convert (((hasDerivAt_id' x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const
    ((2*(n:ℝ)+1)*2^n*n.factorial) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [div_pow,← neg_one_mul (x^2),mul_pow,← pow_mul]
  field_simp
  ring

theorem primitive_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) (HD.S n (-x^2/2)) x := by
  induction n with
  | zero => rw [show primitive 0 = term 0 by ext; simp [primitive]]; simpa [HD.S] using term_diff 0 x
  | succ n ih =>
    have he : primitive (n+1) = fun x => primitive n x+term (n+1) x := by
      ext t
      rw [primitive, primitive, Finset.sum_range_succ _ (n+1)]
    rw [he,HD.S,Finset.sum_range_succ _ (n+1)]
    exact ih.add (term_diff _ _)

theorem primitive_zero (n : ℕ) : primitive n 0 = 0 := by simp [primitive,term]

theorem lower (hn : Odd n) (hx : 0 ≤ x) : primitive n x ≤ H x - K/2 := by
  obtain ⟨z,_,h⟩ := TZ.mvt hx (fun t _ => (primitive_diff n t).sub (H_deriv t))
  rw [primitive_zero,H_zero] at h
  have he : HD.S n (-z^2/2) ≤ TG.G z := exp_lo hn (x:=-z^2/2) (by nlinarith)
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr hx)]

theorem upper (hn : Even n) (hx : x ≤ 0) : primitive n x ≤ H x - K/2 := by
  obtain ⟨z,_,h⟩ := TZ.mvt hx (fun t _ => (primitive_diff n t).sub (H_deriv t))
  rw [primitive_zero,H_zero] at h
  have he : TG.G z ≤ HD.S n (-z^2/2) := exp_hi hn (x:=-z^2/2) (by nlinarith)
  linarith only [h,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx)]

end Planar.Z8I