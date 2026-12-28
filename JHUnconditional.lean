import JHRaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem S_moment (hn : 0 < n) (k : ℕ) :
    Integrable (fun z => S n z^k) (raw n) ∧
    (∫ z, S n z^k ∂raw n) = ((n-1+k).factorial:ℝ) / ((n-1).factorial:ℝ) := by
  have ht := HR.kernel_moment k (n-1) measurableSet_Ioi (Subset.refl _)
    (show 0 < ((n-1).factorial:ℝ) by positivity)
  have hh : Measurable (fun t : ℝ => t^k) := measurable_id.pow_const _
  rw [HD.w_total,← HR.gammaSucc,← S_gammaSucc hn,
    integrable_map_measure hh.aestronglyMeasurable (S_meas n).aemeasurable,
    integral_map (S_meas n).aemeasurable hh.aestronglyMeasurable] at ht
  exact ht

theorem S_moment_step (hn : 0 < n) (k : ℕ) :
    (∫ z, S n z^(k+1) ∂raw n) = ((n:ℝ)+k)*(∫ z, S n z^k ∂raw n) := by
  rw [(S_moment hn _).2,(S_moment hn _).2,← Nat.add_assoc,Nat.factorial_succ,
    show n-1+k+1 = n+k by omega,Nat.cast_mul,Nat.cast_add,mul_div_assoc]

theorem S_mean (hn : 0 < n) : (∫ z, S n z ∂raw n) = n := by
  simpa using S_moment_step hn 0

theorem S_square (hn : 0 < n) : (∫ z, S n z^2 ∂raw n) = ((n:ℝ)+1)*n := by
  simpa [S_mean hn] using S_moment_step hn 1

theorem S_int_raw (hn : 0 < n) : Integrable (S n) (raw n) := by simpa using (S_moment hn 1).1

theorem U_int_raw (hn : 0 < n) : Integrable (U n) (raw n) :=
  ((S_int_raw hn).sub (integrable_const _)).div_const _

theorem U_square (hn : 0 < n) :
    Integrable (fun z => U n z^2) (raw n) ∧ (∫ z, U n z^2 ∂raw n) = 1 := by
  have he : (fun z => U n z^2) = fun z => (S n z^2 - (2*(n:ℝ))*S n z + (n:ℝ)^2)/n := by
    ext z
    rw [U,div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hi := (S_moment hn 2).1
  have hj := (S_int_raw hn).const_mul (2*(n:ℝ))
  rw [he]
  refine ⟨((hi.sub hj).add (integrable_const _)).div_const _,?_⟩
  erw [integral_div,integral_add (hi.sub hj) (integrable_const _),integral_sub hi hj,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,S_mean hn,S_square hn]
  field_simp
  ring

theorem U_abs_bound (hn : 0 < n) : (∫ z, |U n z| ∂raw n) ≤ 1 := by
  have hi := (integrable_const (1:ℝ) (μ:=raw n)).add (U_square hn).1
  have he : ∀ z, |U n z| ≤ (1+U n z^2)/2 := by
    intro z
    nlinarith only [sq_nonneg (|U n z|-1),sq_abs (U n z)]
  apply (integral_mono (U_int_raw hn).abs (hi.div_const 2) he).trans
  erw [integral_div,integral_add (integrable_const _) (U_square hn).1,integral_const,
    measureReal_univ_eq_one,one_smul,(U_square hn).2]
  norm_num

end Planar.JH
