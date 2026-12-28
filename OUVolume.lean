import OUQuadratic
import NIFamily
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OU
open Dimension NI ND NP NJ OQ ON
variable {n m : ℕ} {A B K D : Set (Space n)} {p : Dual n}
  {X Y Z W : Set (Space (m+2))} {x t a b τ r c : ℝ}
variable {s u : ℝ}
open ND Ref

/-- Homogenize the polynomial of the chord into that of the positive
Minkowski sum. -/
theorem positive_polynomial (hk : PR.Solid K) (hd : PR.Solid D) :
    ∃ P : Polynomial ℝ, P.natDegree≤n ∧ P.coeff 0=volume.real K ∧
      ∀ t≥0, P.eval t=(1+t)^n*(path K D).eval (t/(1+t)) := by
  let P := path K D
  let R : Polynomial ℝ := ∑ i∈Finset.range (n+1),
    Polynomial.C (P.coeff i)*Polynomial.X^i*(1+Polynomial.X)^(n-i)
  have he (t : ℝ) (ht : 0≤t) :
      R.eval t=(1+t)^n*(path K D).eval (t/(1+t)) := by
    rw [NI.reverse_sum (OQ.degree hk hd) (show 0<1+t by positivity)]
    simp only [R,P,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one]
  refine ⟨R,?_,?_,he⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hu : (1+(Polynomial.X:Polynomial ℝ)).natDegree≤1 :=
      (Polynomial.natDegree_add_le ..).trans (by simp)
    have hv : ((1+(Polynomial.X:Polynomial ℝ))^(n-i)).natDegree≤n-i :=
      Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hu).trans_eq (Nat.mul_one _))
    have hh : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add ((Polynomial.natDegree_C_mul_le ..).trans ?_) hv).trans_eq
        (Nat.add_sub_of_le hh))
    simp
  rw [Polynomial.coeff_zero_eq_eval_zero,he 0 le_rfl,add_zero,one_pow,zero_div,one_mul,
    OQ.start hk hd]

theorem positive_volume (hk : PR.Solid K) (hd : PR.Solid D) (ht : 0<t) :
    (1+t)^n*(path K D).eval (t/(1+t)) = volume.real (K+t • D) := by
  have hp : 0<1+t := by positivity
  have hi : t/(1+t)∈Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le,((div_lt_one hp).mpr (by linarith)).le⟩
  have hh : (1+t) • ON.segment K D (t/(1+t)) = (1:ℝ) • K+t • D := by
    apply eq_support (solid_scaled (stable hk hd hi) hp) (solid_mix hk hd 1 ht)
    intro p
    rw [sup_scaled (stable hk hd hi) hp,support hk hd hi,layer_support hk hd zero_le_one ht]
    rw [mul_add,←mul_assoc,←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
    ring
  rw [one_smul] at hh
  rw [value hk hd hi,←NI.smul_volume _ hp.le,hh]

end Planar.OU