import JHCap

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem below_sum_int (hn : 0 < n) (ha : 0 < cut n t) :
    Integrable (S n) (below n t) := by simpa using (below_raw hn ha 1).1

theorem below_info (hn : 0 < n) (ha : 0 < cut n t) :
    ∀ᵐ x ∂below n t, info (pdf n t) x = S n x + Real.log (F n (cut n t)) := by
  filter_upwards [below_cap n t] with x hx
  rw [info,pdf_log hn ha hx]
  ring

theorem below_centered (hn : 0 < n) (ha : 0 < cut n t) :
    ∀ᵐ x ∂below n t, QP.centered (below n t) (pdf n t) x = S n x - ∫ z, S n z ∂below n t := by
  letI := below_prob hn ha
  filter_upwards [below_info hn ha] with x hx
  rw [QP.centered,entropy,hx,integral_congr_ae (below_info hn ha),
    integral_add (below_sum_int hn ha) (integrable_const _),integral_const,measureReal_univ_eq_one,
    one_smul]
  ring

theorem below_integrable (hn : 0 < n) (ha : 0 < cut n t) (k : ℕ) :
    Integrable (fun x => QP.centered (below n t) (pdf n t) x ^ k) (below n t) := by
  letI := below_prob hn ha
  let m := ∫ z, S n z ∂below n t
  apply (integrable_const ((cut n t + |m|)^k)).mono'
    ((((pdf_meas n t).log.neg.sub measurable_const).pow_const _).aestronglyMeasurable)
  filter_upwards [below_centered hn ha,below_cap n t] with x hx hc
  have hp : 0 ≤ S n x := Finset.sum_nonneg (fun i _ => hc.1 i)
  change ‖QP.centered (below n t) (pdf n t) x ^ k‖ ≤ _
  rw [hx,Real.norm_eq_abs,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hp]
  exact add_le_add_right hc.2 _

theorem below_spec (hn : 0 < n) (ha : 0 < cut n t) : Density (below n t) (pdf n t) := by
  letI := below_prob hn ha
  refine ⟨pdf_meas n t,pdf_nn n t,pdf_concave hn ha,below_density hn ha,?_,?_,
    below_integrable hn ha 2,below_integrable hn ha 3⟩
  · simpa only [← pdf_support hn ha,mem_setOf_eq] using below_cap n t
  exact ((below_sum_int hn ha).add (integrable_const _)).congr (EventuallyEq.symm (below_info hn ha))

theorem below_variance (hn : 0 < n) (ha : 0 < cut n t) :
    variance (below n t) (pdf n t) = wn n t*n := by
  letI := below_prob hn ha
  let m := ∫ z, S n z ∂below n t
  have hi := (below_raw hn ha 2).1
  have hj := (below_sum_int hn ha).const_mul (2*m)
  have he : (fun x => QP.centered (below n t) (pdf n t) x^2) =ᵐ[below n t]
      (fun x => S n x^2 - (2*m)*S n x + m^2) := by
    filter_upwards [below_centered hn ha] with x hx
    rw [hx]
    unfold m
    ring
  erw [variance,integral_congr_ae he,integral_add (hi.sub hj) (integrable_const _),integral_sub hi hj,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,wn,
    div_mul_cancel₀ _ (by positivity),← (finite_mean_var hn ha).2]
  unfold m
  ring

end Planar.JH
