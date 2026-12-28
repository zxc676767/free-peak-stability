import OPWindow
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

variable {x b d : ℝ}


def conversion (n : ℕ) (s u v y : ℝ) :=
  Real.exp (-y)*|q u v y| *((n:ℝ)*(target n s*T s y)^(n-1))

def amplitude (m : ℕ) (s u v : ℝ) :=
  2*((m+1:ℕ):ℝ)*target (m+2) s*T s u*T s v/(T s v-T s u)^2

def cap (s u v y : ℝ) :=
  if y<u then (T s u-T s y)*(T s v-T s u)/T s u
  else if v<y then (T s y-T s v)*(T s v-T s u)/T s v
  else (T s v-T s y)*(T s y-T s u)/T s y

def full (m : ℕ) (s u v y : ℝ) :=
  conversion (m+2) s u v y*(amplitude m s u v*cap s u v y)

theorem cap_between (hy : y∈Icc u v) :
    cap s u v y=(T s v-T s y)*(T s y-T s u)/T s y := by
  rw [cap,if_neg (not_lt.mpr hy.1),if_neg (not_lt.mpr hy.2)]

theorem cap_nn (h : Roots n s u v) (hy : 0<y) : 0≤cap s u v y := by
  have h₁ := T_pos s h.lo
  have h₂ := T_pos s (h.lo.trans h.hi)
  have h₃ := T_pos s hy
  have hd := sub_pos.mpr (T_strict s h.hi)
  unfold cap
  split
  · next he => have := sub_pos.mpr (T_strict s he);positivity
  split
  · next he => have := sub_pos.mpr (T_strict s he);positivity
  next h₀ h₀' =>
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ((T_strict s).monotone (le_of_not_gt h₀')))
      (sub_nonneg.mpr ((T_strict s).monotone (le_of_not_gt h₀)))) h₃.le

theorem amplitude_pos (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    0<amplitude m s u v := by
  have h₁ := T_pos s h.lo
  have h₂ := T_pos s (h.lo.trans h.hi)
  have ht := target_pos hs
  have hd := sub_pos.mpr (T_strict s h.hi)
  unfold amplitude
  positivity

theorem alpha_product (h : Roots n s u v) (hy : y∈Ioo u v) :
    alpha s u v 0 y*(1-alpha s u v 0 y) =
    T s u*T s v/(T s v-T s u)^2 * (cap s u v y/T s y) := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  have ht := T_pos s (h.lo.trans hy.1)
  rw [cap_between (Ioo_subset_Icc_self hy)]
  unfold alpha bracket
  simp only [add_zero]
  field_simp
  ring

theorem full_middle (h : Roots (m+2) s u v) (hy : y∈Ioo u v) :
    full m s u v y=window m s u v y := by
  have hd := sub_pos.mpr (T_strict s h.hi)
  have ht := T_pos s (h.lo.trans hy.1)
  rw [window,mul_assoc (_/2),alpha_product h hy]
  unfold full factorAt conversion amplitude
  rw [show m+2-1=m+1 by omega,pow_succ (target _ _ * _) (m+1)]
  field_simp
  ring

end Planar.OP
