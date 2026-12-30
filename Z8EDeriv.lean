import Z8EPoint
import Z8EMills
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}



open QC

def first (x : ℝ) := 1-x*mills x
def third (x : ℝ) := 2*first x - x*second x
def fourth (x : ℝ) := 3*second x - x*third x

theorem second_rec (x : ℝ) : second x = mills x - x*first x := by
  unfold first second
  ring

theorem mills_deriv (t : ℝ) : HasDerivAt mills (-first t) t := by
  have h := TG.G_pos t
  unfold first
  rw [show mills = (fun u => (TG.K-TG.H u)/TG.G u) by ext; rw [mills_alt]]
  convert ((TG.H_deriv t).const_sub TG.K).div (TG.G_deriv t) h.ne' using 1
  field_simp
  ring

theorem first_deriv (t : ℝ) : HasDerivAt first (-second t) t := by
  convert ((hasDerivAt_id' t).mul (mills_deriv t)).const_sub 1 using 1
  rw [second_rec]
  ring

theorem second_deriv (t : ℝ) : HasDerivAt second (-third t) t := by
  rw [show second = fun x => mills x-x*first x by ext; rw [second_rec]]
  convert (mills_deriv t).sub ((hasDerivAt_id' t).mul (first_deriv t)) using 1
  unfold third
  ring

theorem third_deriv (t : ℝ) : HasDerivAt third (-fourth t) t := by
  convert ((first_deriv t).const_mul 2).sub ((hasDerivAt_id' t).mul (second_deriv t)) using 1
  unfold fourth
  ring

theorem mills_nn (x : ℝ) : 0 ≤ mills x :=
  div_nonneg (sub_nonneg.mpr (Phi_bounds x).2) (phi_pos _).le

theorem first_nn (x : ℝ) : 0 ≤ first x := sub_nonneg.mpr (mills_slope x)

/-- Weighted monotonicity gives positivity without passing to a limit.
If u(x)G(x)<0 then y u(y)G(y) tends to minus infinity from above,
contradicting the explicit lower bound -4. -/
theorem weighted {u D : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (D x) x)
    (hs : ∀ x, D x - x*u x ≤ 0) (hb : ∀ x ≥ 1, -2*x ≤ u x) (x : ℝ) :
    0 ≤ u x := by
  by_contra! he
  have h₀ := mul_neg_of_neg_of_pos he (TG.G_pos x)
  have h₁ := neg_pos.mpr h₀
  let y := 1+|x|+5/(-(u x*TG.G x))
  have h₂ : 0 < 5/(-(u x*TG.G x)) := by positivity
  have hy : 1 ≤ y := by unfold y; linarith [abs_nonneg x]
  have hy' : 0 < y := by linarith only [hy]
  have hx : x ≤ y := by unfold y; linarith [le_abs_self x]
  have h₃ : 5/(-(u x*TG.G x)) < y := by unfold y; linarith [abs_nonneg x]
  rw [div_lt_iff₀ h₁] at h₃
  have h₄ := Real.add_one_le_exp (y^2/2)
  have h₅ : y^2 * TG.G y ≤ 2 := by
    rw [TG.G,neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h₄]
  obtain ⟨t,_,ht⟩ := TZ.mvt hx (fun t _ => (hd t).mul (TG.G_deriv t))
  have ht' := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (hs t) (TG.G_pos t).le) (sub_nonneg.mpr hx)
  have h₆ : u y * TG.G y ≤ u x * TG.G x := by linarith only [ht,ht']
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_left h₆ hy'.le,
    mul_le_mul_of_nonneg_right (hb y hy) (mul_nonneg hy'.le (TG.G_pos y).le)]

theorem second_nn (x : ℝ) : 0 ≤ second x := by
  apply weighted second_deriv _ _ x
  · intro t
    unfold third
    linarith only [first_nn t]
  intro t ht
  rw [second_rec]
  have hh : 0 ≤ t := by linarith
  have hu : first t ≤ 1 := sub_le_self _ (mul_nonneg hh (mills_nn _))
  linarith only [hh,mills_nn t,mul_le_mul_of_nonneg_left hu hh]

theorem third_nn (x : ℝ) : 0 ≤ third x := by
  apply weighted third_deriv _ _ x
  · intro t
    unfold fourth
    linarith only [second_nn t]
  intro t ht
  have hh : 0 ≤ t := by linarith
  have hu : second t ≤ 1 := by
    rw [second_rec]
    linarith only [mul_nonneg hh (first_nn t),mills_decr ht,one_mills]
  unfold third
  linarith only [hh,first_nn t,mul_le_mul_of_nonneg_left hu hh]

theorem fourth_nn (x : ℝ) : 0 ≤ fourth x := by
  have hd (t : ℝ) : HasDerivAt fourth (t*fourth t - 4*third t) t := by
    convert ((second_deriv t).const_mul 3).sub ((hasDerivAt_id' t).mul
      (third_deriv t)) using 1
    ring
  apply weighted hd _ _ x
  · intro t
    linarith only [third_nn t]
  intro t ht
  have hh : 0 ≤ t := by linarith
  have hu : third t ≤ 2 := by
    unfold third first
    linarith only [mul_nonneg hh (second_nn t),mul_nonneg hh (mills_nn t)]
  unfold fourth
  linarith only [second_nn t,mul_le_mul_of_nonneg_left hu hh]

theorem second_decr : Antitone second := by
  intro x y h
  obtain ⟨u,_,he⟩ := TZ.mvt h (fun t _ => second_deriv t)
  linarith only [he,mul_nonneg (third_nn u) (sub_nonneg.mpr h)]

theorem third_decr : Antitone third := by
  intro x y h
  obtain ⟨u,_,he⟩ := TZ.mvt h (fun t _ => third_deriv t)
  linarith only [he,mul_nonneg (fourth_nn u) (sub_nonneg.mpr h)]

theorem second_tangent (x y : ℝ) : second x - third x*(y-x) ≤ second y := by
  rcases le_total x y with h|h
  · obtain ⟨u,hu,he⟩ := TZ.mvt h (fun t _ => second_deriv t)
    linarith only [he,mul_le_mul_of_nonneg_right (third_decr hu.1) (sub_nonneg.mpr h)]
  obtain ⟨u,hu,he⟩ := TZ.mvt h (fun t _ => second_deriv t)
  linarith only [he,mul_le_mul_of_nonneg_right (third_decr hu.2) (sub_nonneg.mpr h)]

end Planar.Z8E