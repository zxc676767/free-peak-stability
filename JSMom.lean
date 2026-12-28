import VSharp
import FGVolume

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


def diff (n : ℕ) (F G : ℝ → ℝ) (x : ℝ) := Real.exp (-x)*(G x^n-F x^n)
def q (u v x : ℝ) := (x-u)*(x-v)
def delta (n : ℕ) (u v : ℝ) (F G : ℝ → ℝ) :=
  ∫ x in Ioi (0:ℝ), |diff n F G x| * |q u v x|
def weight (n : ℕ) (F G : ℝ → ℝ) :=
  ∫ x in Ioi (0:ℝ), |diff n F G x| * (1+x^2)

theorem delta_nn (n : ℕ) (u v : ℝ) (F G : ℝ → ℝ) : 0 ≤ delta n u v F G :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem diff_mom (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G)
    {i : ℕ} (hi : i≤2) :
    IntegrableOn (fun x => diff n F G x*x^i) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), diff n F G x*x^i) = moment n G i-moment n F i := by
  have he : (fun x => diff n F G x*x^i) = fun x =>
      (Real.exp (-x)*G x^n*x^i)-(Real.exp (-x)*F x^n*x^i) := by
    ext x
    rw [diff,mul_sub,sub_mul]
  rw [he]
  exact ⟨(moment_int hG hs hi).sub (moment_int hF hs hi),
    integral_sub (moment_int hG hs hi) (moment_int hF hs hi)⟩

theorem diff_zero (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G) :
    IntegrableOn (diff n F G) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), diff n F G x) = moment n G 0-moment n F 0 := by
  simpa only [pow_zero,mul_one] using diff_mom hs hF hG (by norm_num : 0≤2)

theorem diff_quad (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G) (u v : ℝ) :
    IntegrableOn (fun x => diff n F G x*q u v x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), diff n F G x*q u v x) =
      (moment n G 2-(u+v)*moment n G 1+u*v*moment n G 0)-
      (moment n F 2-(u+v)*moment n F 1+u*v*moment n F 0) := by
  have h₀ := diff_zero hs hF hG
  have h₁ := diff_mom hs hF hG (by norm_num : 1≤2)
  have h₂ := diff_mom hs hF hG (le_refl 2)
  have he : (fun x => diff n F G x*q u v x) = fun x =>
      (diff n F G x*x^2)-(u+v)*(diff n F G x*x^1)+(u*v)*diff n F G x := by
    ext x
    unfold q
    ring
  rw [he]
  have hm : IntegrableOn (fun x => diff n F G x*x^2-(u+v)*(diff n F G x*x^1)) (Ioi 0) := h₂.1.sub (h₁.1.const_mul (u+v))
  refine ⟨hm.add (h₀.1.const_mul (u*v)),?_⟩
  rw [integral_add hm (h₀.1.const_mul _),integral_sub h₂.1 (h₁.1.const_mul _),
    integral_const_mul,integral_const_mul,h₀.2,h₁.2,h₂.2]
  ring

theorem delta_int (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G) (u v : ℝ) :
    IntegrableOn (fun x => |diff n F G x| * |q u v x|) (Ioi 0) := by
  simpa only [IntegrableOn,abs_mul] using (diff_quad hs hF hG u v).1.abs

theorem weight_int (hs : 0<1+(n:ℝ)*s) (hF : Arc s F) (hG : Arc s G) :
    IntegrableOn (fun x => |diff n F G x| * (1+x^2)) (Ioi 0) := by
  have h := (diff_zero hs hF hG).1.abs.add (diff_mom hs hF hG (le_refl 2)).1.abs
  simpa only [IntegrableOn,abs_mul,abs_pow,sq_abs,Pi.add_apply,mul_add,mul_one] using h

end Planar.JS
