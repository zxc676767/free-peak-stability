import XTWeight

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {n : ℕ} {s t m B y z : ℝ} {e : ℕ → ℝ → ℝ}

theorem w_deriv (hn : 0<n) (s y : ℝ) : HasDerivAt (w n s)
    ((n:ℝ)*w (n-1) s y-(1+(n:ℝ)*s)*w n s y) y := by
  have he : Real.exp (-s*y)=1-s*T s y := by
    by_cases h : s=0
    · simp [h]
    rw [T,if_neg h,mul_div_cancel₀ _ h]
    ring
  have h := ((hasDerivAt_id' y).neg.exp).mul ((T_deriv s y).pow n)
  change HasDerivAt (w n s) _ y at h
  convert h using 1
  unfold w
  rw [he,show T s y^n=T s y^(n-1)*T s y by rw [←pow_succ,Nat.sub_add_cancel hn]]
  ring

theorem w_primitive (hn : 0<n) (s : ℝ) (ht : 0<t) :
    (n:ℝ)*(∫ y in Ioc 0 t, w (n-1) s y) - (1+(n:ℝ)*s)*(∫ y in Ioc 0 t, w n s y) =
      w n s t := by
  have hi : Continuous (fun y => (n:ℝ)*w (n-1) s y) := continuous_const.mul (w_cont _ _)
  have hj : Continuous (fun y => (1+(n:ℝ)*s)*w n s y) := continuous_const.mul (w_cont _ _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => w_deriv hn s y) ((hi.sub hj).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable ..) (hj.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le,
    show w n s 0=0 by simp [w,T_zero,zero_pow hn.ne'],sub_zero] at h
  exact h

theorem w_step (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    (n:ℝ)*FG.J (n-1) s 0 = (1+(n:ℝ)*s)*FG.J n s 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [FG.J_next hs,Nat.succ_sub_one,Nat.cast_succ]
    have hp : 0<1+((k:ℝ)+1)*s := by simpa using hs
    field_simp

def signed (n : ℕ) (s m y : ℝ) := w (n-1) s y - m*w n s y

theorem signed_int (hs : 0<1+(n:ℝ)*s) (m : ℝ) :
    IntegrableOn (signed n s m) (Ioi 0) :=
  (w_int (smaller hs (Nat.sub_le n 1))).sub ((w_int hs).const_mul m)

theorem signed_abs (hn : 0<n) (s m : ℝ) (hy : 0<y) :
    |signed n s m y| = loss n s m y := by
  rw [signed,←w_inv hn s hy,mul_comm m,←mul_sub,abs_mul,abs_of_pos (w_pos n s hy)]
  rfl

theorem signed_split (hs : 0<1+(n:ℝ)*s) (m : ℝ) :
    (∫ y in Ioc 0 (cut n s), signed n s m y) - (∫ y in Ioi (cut n s), signed n s m y) =
      2*(∫ y in Ioc 0 (cut n s), w (n-1) s y) - FG.J (n-1) s 0 := by
  obtain ⟨ht,hl,hr⟩ := cut_spec hs
  have hi := w_int (smaller hs (Nat.sub_le n 1))
  have hj : IntegrableOn (fun y => m*w n s y) (Ioi 0) := (w_int hs).const_mul m
  have hh := split ht hi
  rw [mass] at hh
  unfold signed
  rw [integral_sub (hi.mono_set Ioc_subset_Ioi_self) (hj.mono_set Ioc_subset_Ioi_self),
    integral_sub (hi.mono_set (Ioi_subset_Ioi ht.le)) (hj.mono_set (Ioi_subset_Ioi ht.le)),
    integral_const_mul,integral_const_mul,hl,hr]
  linarith only [hh]

theorem spread_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    spread n s = 2*(∫ y in Ioc 0 (cut n s), w (n-1) s y) - FG.J (n-1) s 0 := by
  have ht := (cut_spec hs).1
  rw [spread,split ht (loss_int hn hs _),←signed_split hs (median n s),sub_eq_add_neg,
    ←integral_neg]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have he : (T s (cut n s))⁻¹≤(T s y)⁻¹ :=
      (inv_le_inv₀ (T_pos s ht) (T_pos s hy.1)).mpr ((T_strict s).monotone hy.2)
    rw [loss,median,abs_of_nonneg (sub_nonneg.mpr he),signed,←w_inv hn s hy.1]
    ring
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have he : (T s y)⁻¹≤(T s (cut n s))⁻¹ :=
    (inv_le_inv₀ (T_pos s (ht.trans hy)) (T_pos s ht)).mpr ((T_strict s).monotone hy.le)
  change loss _ _ _ y = -signed n s (median n s) y
  rw [loss,median,abs_of_nonpos (sub_nonpos.mpr he),signed,←w_inv hn s (ht.trans hy)]
  ring

/-- The deviation integral has a closed boundary formula. -/
theorem spread_formula (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    spread n s = 2*w n s (cut n s)/(n:ℝ) := by
  obtain ⟨ht,hl,_⟩ := cut_spec hs
  have he := w_primitive hn s ht
  rw [hl] at he
  rw [spread_eq hn hs,eq_div_iff (by positivity : (n:ℝ)≠0)]
  linarith only [he,w_step hn hs]

theorem spread_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) : 0<spread n s := by
  rw [spread_formula hn hs]
  exact div_pos (mul_pos (by norm_num) (w_pos _ _ (cut_spec hs).1)) (by positivity)

end Planar.XT
