import NICoeff

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open Polynomial

/-- The remainder here is an actual polynomial, also for powers 0, 1 and 2. -/
theorem binomial (k : ℕ) (a : ℝ) : ∃ Q : Polynomial ℝ, ∀ t : ℝ,
    (1-t*a)^k=1-(k:ℝ)*a*t+k*((k:ℝ)-1)/2*a^2*t^2+t^3*Q.eval t := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨Q*(1-X*C a)-C (k*((k:ℝ)-1)/2*a^3),?_⟩
    intro t
    rw [pow_succ,hQ]
    simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C,Nat.cast_succ]
    ring

set_option maxHeartbeats 600000 in
theorem undo (m : ℕ) (a x z : ℝ) (R : ℕ → ℝ) :
    ∃ Q : Polynomial ℝ, ∀ t : ℝ, FG.poly m x z R t (1-t*a) =
      1+((m+2:ℕ):ℝ)*(x-a)*t+((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*(z-2*a*x+a^2)*t^2+t^3*Q.eval t := by
  obtain ⟨P,hP⟩ := binomial (m+2) a
  obtain ⟨S,hS⟩ := binomial (m+1) a
  obtain ⟨U,hU⟩ := binomial m a
  let L : Polynomial ℝ := ∑ j∈Finset.range m, C (R j)*X^j*(1-X*C a)^(m-1-j)
  have hL (t : ℝ) : L.eval t=∑ j∈Finset.range m,R j*t^j*(1-t*a)^(m-1-j) := by
    simp [L,eval_finset_sum]
    rw [mul_comm t a]
  let b := ((m+2:ℕ):ℝ)*x
  let c := ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*z
  refine ⟨P+C b*(C (((m+1:ℕ):ℝ)*m/2*a^2)+X*S)+
     C c*(C (-(m:ℝ)*a)+X*C (m*((m:ℝ)-1)/2*a^2)+X^2*U)+L,?_⟩
  intro t
  rw [FG.poly,hP,hS,hU,← hL]
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,b,c]
  push_cast
  ring

end Planar.NI
