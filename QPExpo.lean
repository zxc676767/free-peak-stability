import QPUniform
import QPProduct
import QPLatent
import QPChart

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


theorem expo (k : ℕ) : Spec (raw k) id (sumE k) k (2*k) := by
  induction k with
  | zero =>
    have h : QL.unif 0 = id := funext fun _ => Subsingleton.elim _ _
    have e : sumE 0 = fun _ => 0 := by ext;simp [sumE]
    simpa only [h, e,Nat.cast_zero,mul_zero] using uniform 0
  | succ k ih =>
    have h := (exp_spec.prod ih).pull (F:=id) (chart_hd k) (fun _ => rfl)
    have e : (fun z : QL.X k => (z.1-1)+sumE k z.2) ∘ hd k = sumE (k+1) := by
      ext x
      simp only [Function.comp_apply,hd_apply,sumE,Fin.sum_univ_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [e] at h
    convert h using 1 <;> push_cast <;> ring

end Planar.QP
