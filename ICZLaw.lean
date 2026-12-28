import ICZTriangle
import ICZIntegrable
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


/-- Unnormalized law of the size-biased product radius, tested through its reciprocal. -/
def raw (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) :=
   ∫ ξ in Ioc (0:ℝ) 1, ∫ y in Ioi 0, kernel n s φ ξ y

def star (n : ℕ) (s : ℝ) (φ : ℝ → ℝ) := raw n s φ / FG.J n s 0

theorem scale_inv (n : ℕ) (hp : 0<1+s) (z : ℝ) :
    factor n s * (T (s/(1+s)) ((1+s)*z))⁻¹ = invRad n (T s z) := by
  rw [T_scale hp,factor,invRad,mul_inv,←mul_assoc,mul_inv_cancel_right₀ hp.ne',div_eq_mul_inv _ (T s z)]

theorem edge_scale (n : ℕ) (hp : 0<1+s) (φ : ℝ → ℝ) (z : ℝ) :
    Real.exp (-z)*edge n s φ z = (n:ℝ)/(1+s)^(n-1) *
      (w (n-1) (s/(1+s)) ((1+s)*z) * φ (factor n s * (T (s/(1+s)) ((1+s)*z))⁻¹)) := by
  rw [edge,scale_inv n hp,w,T_scale hp,show -((1+s)*z) = -z + -s*z by ring,
    Real.exp_add,mul_pow]
  field_simp
  ring

theorem raw_law (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {φ : ℝ → ℝ}
    (hm : Measurable φ) {a b : ℝ} (hb : ∀ x>0, |φ x| ≤ a + b*x) :
    raw n s φ = (n:ℝ)/(1+s)^n *
      ∫ z in Ioi 0, w (n-1) (s/(1+s)) z * φ (factor n s * (T (s/(1+s)) z)⁻¹) := by
  have hp := scale_pos hn hs
  rw [raw,triangle_integral (by omega) s hm (kernel_integrable hn hs hm hb)]
  simp_rw [edge_scale n hp φ]
  rw [integral_const_mul,integral_comp_mul_left_Ioi
    (fun z => w (n-1) (s/(1+s)) z * φ (factor n s * (T (s/(1+s)) z)⁻¹)) 0 hp,
    mul_zero,smul_eq_mul,←mul_assoc,←div_eq_mul_inv]
  rw [show (1+s)^n=(1+s)^(n-1)*(1+s) by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

theorem scale_mass (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    FG.J n s 0 = (n:ℝ)/(1+s)^n * FG.J (n-1) (s/(1+s)) 0 := by
  have h := raw_law hn hs (φ:=fun _ => 1) measurable_const (a:=1) (b:=0)
    (fun _ _ => by simp)
  simpa only [raw,kernel,mul_one,integral_const_mul,XT.mass,integral_mul_const,
    radial_mass (by omega : 0<n),one_mul] using h

/-- Pushforward identity for all measurable tests of at most linear growth.
The reciprocal clock law is an exact scaled lower-dimensional law. -/
theorem star_law (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {φ : ℝ → ℝ}
    (hm : Measurable φ) {a b : ℝ} (hb : ∀ x>0, |φ x| ≤ a + b*x) :
    star n s φ =
      (∫ z in Ioi 0, w (n-1) (s/(1+s)) z * φ (factor n s * (T (s/(1+s)) z)⁻¹)) /
        FG.J (n-1) (s/(1+s)) 0 := by
  have hp := scale_pos hn hs
  rw [star,raw_law hn hs hm hb,scale_mass hn hs,mul_div_mul_left _ _ (by positivity)]

theorem star_mean (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    star n s (fun x => x) = q n s := by
  rw [star_law hn hs measurable_id' (a:=0) (b:=1) (fun x hx => by simp [abs_of_pos hx])]
  simp_rw [mul_left_comm _ (factor n s)]
  rw [integral_const_mul,mean_integral (by omega) (reduced_pos hn hs),
      ←mul_assoc,mean_eq hn hs,mul_div_cancel_right₀ _ (FG.J_pos (reduced_pos hn hs)).ne']

end Planar.ICZ
