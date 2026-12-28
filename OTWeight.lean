import OPShape
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}


/-- The integrated coefficient retains the absolute quadratic on both
exterior intervals in the transformed height. -/
def prefactor (m : ℕ) (s u v : ℝ) :=
  2*((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*target (m+2) s^(m+2)*T s u*T s v/(T s v-T s u)^2

def sharpWeight (m : ℕ) (s u v y : ℝ) :=
  prefactor m s u v * (Real.exp (-y)*T s y^m*|(T s y-T s u)*(T s y-T s v)| * |q u v y|)

def sharpCap (s u v y : ℝ) :=
  |(T s y-T s u)*(T s y-T s v)| / T s y

theorem sign_product (s u v y : ℝ) :
    |(T s y-T s u)*(T s y-T s v)| * |q u v y|=
      (T s y-T s u)*(T s y-T s v)*q u v y := by
  have hp (x : ℝ) : 0≤(T s y-T s x)*(y-x) := by
    rcases le_total x y with h|h
    · exact mul_nonneg (sub_nonneg.mpr ((T_strict s).monotone h)) (sub_nonneg.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((T_strict s).monotone h)) (sub_nonpos.mpr h)
  rw [←abs_mul,abs_of_nonneg]
  rw [q,mul_mul_mul_comm]
  exact mul_nonneg (hp u) (hp v)

theorem sharp_as_rate (m : ℕ) (s u v : ℝ) (hy : 0<y) :
    sharpWeight m s u v y =
      OP.conversion (m+2) s u v y*(OP.amplitude m s u v*sharpCap s u v y) := by
  have ht := T_pos s hy
  unfold sharpWeight prefactor OP.conversion OP.amplitude sharpCap
  rw [show m+2-1=m+1 by omega,mul_pow,pow_succ (T s y) m,pow_succ (target _ _) (m+1)]
  rw [show target (m+2) s^(m+1)* (T s y^m*T s y) =
    target (m+2) s^(m+1)*T s y^m*T s y by ring]
  by_cases hd : T s v-T s u=0
  · simp [hd]
  field_simp
  ring

theorem cap_inside (hy : y∈Icc u v) :
    sharpCap s u v y = OP.cap s u v y := by
  have ha := sub_nonneg.mpr ((T_strict s).monotone hy.1)
  have hb := sub_nonpos.mpr ((T_strict s).monotone hy.2)
  rw [sharpCap,OP.cap_between hy,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb)]
  ring

theorem sharp_middle (h : Roots (m+2) s u v) (hy : y∈Ioo u v) :
    sharpWeight m s u v y=OP.window m s u v y := by
  rw [sharp_as_rate _ _ _ _ (h.lo.trans hy.1),cap_inside (Ioo_subset_Icc_self hy),
    ←OP.full,OP.full_middle h hy]

theorem cap_left (h : Roots n s u v) (hy : 0<y) (hu : y<u) :
    OP.cap s u v y < sharpCap s u v y := by
  have h₁ := T_pos s hy
  have h₂ := T_pos s h.lo
  have h₃ := T_pos s (h.lo.trans h.hi)
  have hx := T_strict s hu
  have hx' := T_strict s (hu.trans h.hi)
  rw [OP.cap,if_pos hu,sharpCap,abs_of_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr hx'.le)),
    div_lt_div_iff₀ h₂ h₁]
  linarith only [mul_pos h₃ (sq_pos_of_pos (sub_pos.mpr hx))]

theorem cap_right (h : Roots n s u v) (hv : v<y) :
    OP.cap s u v y < sharpCap s u v y := by
  have h₁ := T_pos s ((h.lo.trans h.hi).trans hv)
  have h₂ := T_pos s (h.lo.trans h.hi)
  have h₃ := T_pos s h.lo
  have hx := T_strict s hv
  have hx' := T_strict s (h.hi.trans hv)
  rw [OP.cap,if_neg (not_lt.mpr (h.hi.trans hv).le),if_pos hv,sharpCap,abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hx.le)),div_lt_div_iff₀ h₂ h₁]
  linarith only [mul_pos h₃ (sq_pos_of_pos (sub_pos.mpr hx))]

end Planar.OT