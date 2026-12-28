import ICZBase
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


/-- Inverse radius on the size-biased face. -/
def invRad (n : ℕ) (x : ℝ) := ((n:ℝ)-1)/n/x

def kernel (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) (ξ y : ℝ) :=
  (n:ℝ)*ξ^(n-1) * (w n s y * φ (invRad n (ξ*T s y)))

def edge (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) (z : ℝ) :=
  (n:ℝ)*Real.exp (-s*z)*(T s z)^(n-1)*φ (invRad n (T s z))

theorem T_scale (hp : 0<1+s) (z : ℝ) :
    T (s/(1+s)) ((1+s)*z) = (1+s)*T s z := by
  by_cases h : s=0
  · simp [h,T]
  simp only [T,if_neg h,if_neg (div_ne_zero h hp.ne')]
  rw [show -(s/(1+s))*((1+s)*z) = -s*z by field_simp; ring]
  field_simp; ring

theorem ratio_inj (s : ℝ) (hy : 0<y) :
    InjOn (fun z => T s z/T s y) (Ioc 0 y) := by
  exact (show StrictMono (fun z => T s z/T s y) from fun a b hab =>
    div_lt_div_of_pos_right (T_strict s hab) (T_pos s hy)).injective.injOn

theorem ratio_image (s : ℝ) (hy : 0<y) :
    (fun z => T s z/T s y) '' Ioc 0 y = Ioc (0:ℝ) 1 := by
  have hp := T_pos s hy
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨div_pos (T_pos s hz.1) hp,(div_le_one hp).mpr ((T_strict s).monotone hz.2)⟩
  · intro hx
    have h : x*T s y ∈ Icc (T s 0) (T s y) :=
      ⟨by rw [T_zero]; exact (mul_pos hx.1 hp).le,mul_le_of_le_one_left hp.le hx.2⟩
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hy.le (T_continuous s).continuousOn h
    have hz' : 0<z := (T_strict s).lt_iff_lt.mp (by rw [T_zero,he]; exact mul_pos hx.1 hp)
    exact ⟨z,⟨hz',hz.2⟩,(div_eq_iff hp.ne').mpr he⟩

theorem ratio_jac (hn : 0<n) (s : ℝ) (φ : ℝ → ℝ) (hy : 0<y) (z : ℝ) :
    |Real.exp (-s*z) / T s y| • kernel n s φ (T s z/T s y) y =
      Real.exp (-y) * edge n s φ z := by
  have hp := T_pos s hy
  rw [abs_of_pos (div_pos (Real.exp_pos _) hp),smul_eq_mul,kernel,
    div_mul_cancel₀ _ hp.ne',edge,w,div_pow]
  rw [show T s y^n=T s y^(n-1)*T s y by rw [←pow_succ,Nat.sub_add_cancel hn]]
  field_simp; ring

theorem ratio_integral (hn : 0<n) (s : ℝ) (φ : ℝ → ℝ) (hy : 0<y) :
    (∫ ξ in Ioc (0:ℝ) 1, kernel n s φ ξ y) =
      ∫ z in Ioc 0 y, Real.exp (-y) * edge n s φ z := by
  rw [←ratio_image s hy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (f':=fun z => Real.exp (-s*z) / T s y)
    (fun z _ => ((T_deriv s z).div_const (T s y)).hasDerivWithinAt) (ratio_inj s hy)]
  simp only [ratio_jac hn s φ hy]

theorem ratio_integrable (hn : 0<n) (s : ℝ) (φ : ℝ → ℝ) (hy : 0<y)
    (hi : IntegrableOn (fun ξ => kernel n s φ ξ y) (Ioc 0 1)) :
    IntegrableOn (fun z => Real.exp (-y) * edge n s φ z) (Ioc 0 y) := by
  rw [←ratio_image s hy, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (f':=fun z => Real.exp (-s*z) / T s y)
    (fun z _ => ((T_deriv s z).div_const (T s y)).hasDerivWithinAt) (ratio_inj s hy)] at hi
  simpa only [ratio_jac hn s φ hy] using hi

end Planar.ICZ
