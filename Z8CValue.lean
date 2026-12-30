import Z7LResult
import Z8BScore
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1

def M (a : ℝ) := (a - 1 + Real.exp (-a)) / a
def V (a : ℝ) := (1 - 2*a*Real.exp (-a) - Real.exp (-a)^2) / a^2

theorem Vpos (ha : 0 < a) : 0 < V a := by
  let f := fun x : ℝ => 1 - 2*x*Real.exp (-x) - Real.exp (-x)^2
  let g := fun x : ℝ => 2*Real.exp (-x)*(x - 1 + Real.exp (-x))
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := (hasDerivAt_id' x).neg.exp
    convert (((((hasDerivAt_id' x).const_mul 2).mul h).const_sub 1).sub (h.pow 2)) using 1
    dsimp [g];ring
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hg : 0 < g z := mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hz.1.ne')])
  have hz₀ : f 0=0 := by norm_num [f]
  rw [h,hz₀,sub_zero,sub_zero] at hg
  rw [lt_div_iff₀ ha,zero_mul] at hg
  exact div_pos hg (sq_pos_of_pos ha)

theorem integral₁ (ha : 0 < a) :
    (∫ y in J, 1-Real.exp (a*(y-1))) = M a := by
  let f := fun y : ℝ => y-Real.exp (a*(y-1))/a
  have hd (x : ℝ) : HasDerivAt f (1-Real.exp (a*(x-1))) x := by
    convert (hasDerivAt_id' x).sub ((((hasDerivAt_id' x).sub_const 1).const_mul a).exp.div_const a) using 1
    field_simp
  rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((by fun_prop : Continuous (fun y => 1-Real.exp (a*(y-1)))).intervalIntegrable _ _)]
  simp [f,M]
  field_simp

theorem integral₂ (ha : 0 < a) :
    (∫ y in J, (2*y)*(1-Real.exp (a*(y-1)))) - (M a)^2 = V a := by
  let f := fun y : ℝ => y^2-2*(a*y-1)*Real.exp (a*(y-1))/a^2
  have hd (x : ℝ) : HasDerivAt f (2*x*(1-Real.exp (a*(x-1)))) x := by
    have hx := hasDerivAt_id' x
    have h := (((hx.const_mul a).sub_const 1).const_mul 2).mul (((hx.sub_const 1).const_mul a).exp)
    convert (hx.pow 2).sub (h.div_const (a^2)) using 1
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((by fun_prop : Continuous (fun y => (2*y)*(1-Real.exp (a*(y-1))))).intervalIntegrable _ _)]
  simp [f,M,V]
  field_simp
  ring

end Planar.Z8C