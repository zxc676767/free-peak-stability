import MKProject
import MTIntegral

/-! Continuous weighted combinations and their action on normalized generators. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {j i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}

def dualTests (I : Set ℝ) (w : ℝ → ℝ) (η : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  transform I (fun t => η i t * w t) x / transform I w x

theorem test_weight (h : System I 1 w η k) (hi : i ≤ k) :
    IntegrableOn (fun t => (1+t)*|η i t * w t|) I := by
  apply (h.int i hi).congr
  filter_upwards [ae_restrict_mem (μ:=volume) h.dom.isOpen.measurableSet] with t ht
  rw [pow_one,abs_mul,abs_of_pos (h.wp t ht),mul_assoc]

theorem unit_weight (h : System I 1 w η k) :
    IntegrableOn (fun t => (1+t)*|w t|) I := by
  apply (test_weight h (Nat.zero_le k)).congr
  filter_upwards [ae_restrict_mem (μ:=volume) h.dom.isOpen.measurableSet] with t ht
  rw [h.unit t ht,one_mul]

theorem coeff_reg (h : System I 1 w η k) (hj : j ≤ k) (c : Fin (j+1) → ℝ) :
    ContinuousOn (fun t => combo η c t*w t) I ∧
    IntegrableOn (fun t => (1+t)*|combo η c t * w t|) I := by
  have hc : ContinuousOn (fun t => combo η c t*w t) I := by
    refine ContinuousOn.mul (continuousOn_finset_sum _ ?_) h.wc
    exact fun i _ => continuousOn_const.mul (h.cont _ ((Nat.le_of_lt_succ i.isLt).trans hj))
  refine ⟨hc,?_⟩
  let Q (i : Fin (j+1)) (t : ℝ) := |c i| * ((1+t)*|η i.val t*w t|)
  have hQ (i : Fin (j+1)) : IntegrableOn (Q i) I :=
    (test_weight h ((Nat.le_of_lt_succ i.isLt).trans hj)).const_mul _
  refine (integrable_finset_sum Finset.univ (fun i _ => hQ i)).mono'
    (((continuousOn_const.add (continuousOn_id' I)).mul hc.abs).aestronglyMeasurable
      h.dom.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem h.dom.isOpen.measurableSet] with t ht
  have ht' := h.dom.pos _ ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+t)*|combo η c t * w t|),combo,Finset.sum_mul]
  calc
    _ ≤ (1+t)* ∑ i : Fin (j+1), |c i * η i.val t * w t| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (c i),abs_mul]
      unfold Q
      ring

theorem transform_combo (h : System I 1 w η k) (hj : j ≤ k)
    (c : Fin (j+1) → ℝ) (hx : x ∈ Icc 0 (lastPoint I)) :
    combo (dualTests I w η) c x =
      transform I (fun t => combo η c t*w t) x / transform I w x := by
  let Q (i : Fin (j+1)) (t : ℝ) := c i * (η i.val t * w t * project x t)
  have hQ (i : Fin (j+1)) : IntegrableOn (Q i) I := by
    refine ((h.mom_int ((Nat.le_of_lt_succ i.isLt).trans hj) (project_adm h.dom hx)).const_mul
      (c i)).congr ?_
    filter_upwards with t
    unfold Q
    ring
  have e (t : ℝ) : combo η c t * w t * project x t = ∑ i, Q i t := by
    rw [combo,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by unfold Q; ring
  simp only [combo,dualTests,transform,← mul_div_assoc,← Finset.sum_div]
  unfold combo at e
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => hQ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Q
  rw [integral_const_mul]

theorem dual_unit (h : System I 1 w η k) (hx : x ∈ Icc 0 (lastPoint I)) :
    dualTests I w η 0 x = 1 := by
  have he : transform I (fun t => η 0 t * w t) x = transform I w x := by
    apply setIntegral_congr_fun h.dom.isOpen.measurableSet
    intro t ht
    simp only [h.unit t ht,one_mul]
  rw [dualTests,he,div_self (transform_pos h.dom h.wc (unit_weight h) h.wp hx).ne']

end Planar.MT

