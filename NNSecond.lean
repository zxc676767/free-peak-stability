import NNGradient
import NNRate

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] (F : ∀ i, Frame (D i)) {q : Space (n+1)} {P : Polynomial ℝ}

theorem coeff_two (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i)
    (hP : Local (fun t => volume.real (cell D (h+t • d))) P) :
    2*P.coeff 2=∑ i, d i*(F i).rate h d := by
  have hQ : Local (fun t : ℝ => ∑ i, d i*(F i).area (h+t • d)) P.derivative := by
    refine ⟨?_,gradient F hk hp hi hP⟩
    simp only [zero_smul,add_zero,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,
      Nat.cast_zero,zero_add,mul_one,coeff_one F hk hp hi hP]
  have hu : HasDerivWithinAt (fun t : ℝ => ∑ i, d i*(F i).area (h+t • d))
      (∑ i, d i*(F i).rate h d) (Ioi 0) 0 :=
    HasDerivWithinAt.sum (A:=fun i (t : ℝ) => d i*(F i).area (h+t • d))
      fun i _ => ((F i).variation hk (hi i) d).const_mul _
  rw [←hu.derivWithin (uniqueDiffWithinAt_Ioi _),hQ.derivative.derivWithin (uniqueDiffWithinAt_Ioi _),
    Polynomial.coeff_derivative]
  norm_num
  ring

omit [Fintype ι] in
theorem frames (hp : ∀ i, D i q<h i) (hi : ∀ i, Facet D h i) : Nonempty (∀ i, Frame (D i)) := by
  refine ⟨fun i => Classical.choice (frame_exists ?_)⟩
  obtain ⟨x,hx,_⟩ := hi i
  have hu := hp i
  intro he
  rw [he] at hx hu
  exact hu.ne hx

/-- First and second variations of the actual volume under arbitrary
signed displacements. The area rate is taken in the moving support plane,
so its offsets are dⱼ − dᵢ Lⱼ(eᵢ), where Lᵢ(eᵢ) = 1. -/
theorem result (hk : IsCompact (cell D h)) (hp : ∀ i, D i q<h i)
    (hi : ∀ i, Facet D h i) (d : ι → ℝ) :
    ∃ P : Polynomial ℝ, Local (fun t => volume.real (cell D (h+t • d))) P ∧
    ∀ F : ∀ i, Frame (D i), P.coeff 1=∑ i, d i*(F i).area h ∧
      2*P.coeff 2=∑ i, d i*(F i).rate h d ∧
      ∀ i, HasDerivWithinAt (fun t : ℝ => (F i).area (h+t • d)) ((F i).rate h d) (Ioi 0) 0 := by
  obtain ⟨P,hP⟩ := original hk hp d
  exact ⟨P,hP,fun F => ⟨coeff_one F hk hp hi hP,coeff_two F hk hp hi hP,
    fun i => (F i).variation hk (hi i) d⟩⟩

end Planar.NN
