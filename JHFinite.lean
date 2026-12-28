import JHTruncated

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem finite_mean_var (hn : 0 < n) (ha : 0 < cut n t) :
    (∫ z, S n z ∂below n t) = BP.avg n (BP.low 0 (cut n t)) ∧
    (∫ z, S n z^2 ∂below n t) - (∫ z, S n z ∂below n t)^2 = BP.var n (BP.low 0 (cut n t)) := by
  have h1 := (below_raw hn ha 1).2
  simp only [pow_one] at h1
  cases n with
  | zero => omega
  | succ n =>
    rw [h1,(below_raw hn ha 2).2]
    simpa using And.intro (HD.lower_law n ha).1.symm (HD.lower_law n ha).2.symm

theorem finite_var (hn : 0 < n) (ha : 0 < cut n t) :
    (∫ z, U n z ^ 2 ∂below n t) - (∫ z, U n z ∂below n t)^2 = wn n t := by
  letI := below_prob hn ha
  have h1 : Integrable (S n) (below n t) := by simpa using (below_raw hn ha 1).1
  have h2 := (below_raw hn ha 2).1
  have he : (fun z => U n z ^ 2) =
      fun z => (S n z ^2 - (2*(n:ℝ))*S n z + (n:ℝ)^2)/n := by
    ext z
    rw [U,div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hm : (∫ z, U n z ∂below n t) = ((∫ z, S n z ∂below n t)-n)/Real.sqrt n := by
    unfold U
    rw [integral_div,integral_sub h1 (integrable_const _),integral_const,measureReal_univ_eq_one,
      one_smul]
  have hi := h1.const_mul (2*(n:ℝ))
  erw [he,hm,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),integral_div,
    integral_add (h2.sub hi) (integrable_const _),integral_sub h2 hi,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,wn,← (finite_mean_var hn ha).2]
  ring

theorem wn_eq (hn : 0 < n) (ha : 0 < cut n t) :
    wn n t = 1 - (1/Real.sqrt n + t + hnDrop n t)*hnDrop n t := by
  have he : QF.width n (cut n t) = Real.sqrt n*t + QF.dropMean n (cut n t) := by
    rw [QF.width_eq,cut,add_sub_cancel_left]
  rw [wn,QF.variance_eq hn ha,he,hnDrop]
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  rw [show (1/Real.sqrt n + t + QF.dropMean n (cut n t)/Real.sqrt n) =
    (1+(Real.sqrt n*t + QF.dropMean n (cut n t))) / Real.sqrt n by field_simp;ring,
    div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),sub_div,div_self (by positivity)]

theorem wn_cont (hn : 0 < n) : ContinuousOn (wn n) (Ioi (-Real.sqrt n)) := by
  have he : MapsTo (cut n) (Ioi (-Real.sqrt n)) (Ioi 0) := by
    intro t ht
    have hpos := mul_pos (by positivity : 0 < Real.sqrt (n:ℝ))
      (sub_pos.mpr (show -Real.sqrt n < t from ht))
    rw [sub_neg_eq_add,mul_add,Real.mul_self_sqrt (Nat.cast_nonneg n),add_comm] at hpos
    exact hpos
  exact ((QF.var_cont hn).comp (show ContinuousOn (cut n) _ by unfold cut;fun_prop) he).div_const _

end Planar.JH
