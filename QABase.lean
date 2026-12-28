import OTRay
import ORIntegral
import OPMass

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QA
open Dimension NP NJ OP OT
variable {n : ℕ} {S H K : Set (Space n)} {ω : Dir n} {p : Dual n}
  {d ε M : ℝ}

def coef (n : ℕ) (x y : ℝ) :=
  (∑ i ∈ Finset.range n, x^i*y^(n-1-i))*x

theorem coef_diag (hn : 0<n) (x : ℝ) : coef n x x=(n:ℝ)*x^n := by
  rw [coef,geom_sum₂_self,mul_assoc,←pow_succ,Nat.sub_add_cancel hn]

theorem coef_cont (n : ℕ) : Continuous (fun a : ℝ × ℝ => coef n a.1 a.2) := by
  unfold coef
  fun_prop

theorem support_lower (hs : PR.Solid S) (hz : 0∈interior S)
    (hh : PR.Solid H) (h₀ : 0∈interior H) (ht : Touch S ω.1 p) (hd : 0<d) :
    coef n (radial S ω) (radial H ω)*((supVal S p-supVal H p)/d) ≤
      (power S ω-power H ω)/d := by
  have hS := (ray hs hz ht.nz).1
  have hH := (ray hh h₀ ht.nz).1
  have h₁ := ray_le hh h₀ ht.nz p
  rw [ht.eq] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hS.le
  rw [mul_left_comm,show reach S ω.1 = (gauge S ω.1)⁻¹ from rfl,inv_mul_cancel₀ (gauge_good hs hz ht.nz).ne',mul_one] at h₂
  have h₃ : radial S ω*(supVal S p-supVal H p) ≤ radial S ω-radial H ω := by
    rw [ht.support,mul_sub,mul_one]
    exact sub_le_sub_left h₂ _
  have hn : 0 ≤ ∑ i ∈ Finset.range n, (radial S ω)^i*(radial H ω)^(n-1-i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hS.le i) (pow_nonneg hH.le _)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hn
  rw [geom_sum₂_mul] at h₄
  rw [coef,←mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right h₄ hd.le

theorem scalar {x y t c c₀ : ℝ} (he : 0<ε) (hc : |c|≤M) (hδ : |c-c₀|≤ε)
    (h : c*x≤y) : c₀*t-y ≤ ε*(1+|t|)^2 + M^2/ε*|x-t|^2 := by
  have hp : M*|x-t| ≤ ε+M^2/ε*|x-t|^2 := by
    rw [div_mul_eq_mul_div,add_div' _ _ _ he.ne',le_div_iff₀ he]
    nlinarith only [sq_nonneg (M*|x-t|-ε),sq_nonneg (M*|x-t|),sq_nonneg ε]
  have h₁ : (c₀-c)*t ≤ ε*|t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have h₂ : c*(t-x) ≤ M*|x-t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h₃ : 1+|t| ≤ (1+|t|)^2 := by nlinarith [abs_nonneg t]
  linarith only [h,h₁,h₂,hp,mul_le_mul_of_nonneg_left h₃ he.le]

end Planar.QA
