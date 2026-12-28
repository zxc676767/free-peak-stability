import TFBase
import MTOrders
import HRIdentity
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open Ref BP
variable {s : ℝ}

theorem T_mem (s : ℝ) (hy : 0 < y) : T s y ∈ interval s := by
  refine ⟨T_pos s hy,?_⟩
  by_cases h : s = 0
  · simp [h]
  rw [T,if_neg h,mul_div_cancel₀ _ h]
  exact sub_lt_self _ (Real.exp_pos _)

theorem T_image (s : ℝ) : T s '' Ioi 0 = interval s := by
  ext t
  refine ⟨?_,fun ht => BP.reach ht.1 ht.2⟩
  rintro ⟨y,hy,rfl⟩
  exact T_mem s hy

theorem domain (s : ℝ) : Dom (interval s) := by
  refine ⟨⟨_,T_mem s one_pos⟩,fun _ h => h.1,?_,?_⟩
  · intro a b hb ha hab
    refine ⟨ha,?_⟩
    rcases le_total s 0 with h|h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h ha.le) one_pos
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab h) hb.2
  exact isOpen_Ioi.inter (isOpen_lt (continuous_const.mul continuous_id') continuous_const)

theorem time_cont (s : ℝ) : ContinuousOn (time s) (interval s) := by
  unfold time
  by_cases h : s = 0
  · simp only [if_pos h];exact continuousOn_id
  simp only [if_neg h]
  exact ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id' _))).log
    (fun _ ht => (sub_pos.mpr ht.2).ne')).neg.div_const _

theorem time_pos (ht : x ∈ interval s) : 0 < time s x := by
  obtain ⟨t,ht',rfl⟩ := BP.reach ht.1 ht.2
  rwa [time_T]

theorem time_strict (s : ℝ) : StrictMonoOn (time s) (interval s) := by
  intro a ha b hb he
  rwa [← (T_strict s).lt_iff_lt,T_time ha,T_time hb]

theorem time_large (s C : ℝ) : ∃ t ∈ interval s, C < time s t := by
  refine ⟨_,T_mem s (show 0 < max (C+1) 1 from lt_max_of_lt_right one_pos),?_⟩
  rw [time_T]
  exact lt_max_of_lt_left (lt_add_one _)

theorem jac_weight (s : ℝ) (G : ℝ → ℝ) :
    (fun y => |Real.exp (-s*y)| • (G (T s y)*weight s (T s y))) =
    (fun y => G (T s y)*Real.exp (-y)) := by
  ext y
  rw [abs_of_pos (Real.exp_pos _),smul_eq_mul,weight,time_T,mul_left_comm,← Real.exp_add]
  ring_nf

theorem weighted (G : ℝ → ℝ) :
    (∫ t in interval s, G t * weight s t) = ∫ y in Ioi (0:ℝ), G (T s y) * Real.exp (-y) := by
  rw [← T_image s,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (T_deriv s y).hasDerivWithinAt) (T_strict s).injective.injOn,jac_weight]

theorem weighted_int (G : ℝ → ℝ) :
    IntegrableOn (fun t => G t * weight s t) (interval s) ↔
    IntegrableOn (fun y => G (T s y) * Real.exp (-y)) (Ioi 0) := by
  rw [← T_image s,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y _ => (T_deriv s y).hasDerivWithinAt) (T_strict s).injective.injOn,jac_weight]

theorem model (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    TF.Model (interval s) n (weight s) (time s) := by
  refine ⟨domain s,hn,Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (time_cont s)),fun _ _ => Real.exp_pos _,
    time_cont s,time_strict s,?_,?_⟩
  · rw [weighted_int (fun t => (1+t)^n)]
    apply (moment_int (high_arc s (c:=1) zero_le_one) hs (k:=0) (by omega)).integrable.congr
    filter_upwards with y
    simp only [high,pow_zero]; ring
  rw [weighted_int (fun t => time s t*(1+t)^n)]
  apply (moment_int (high_arc s (c:=1) zero_le_one) hs (k:=1) (by omega)).integrable.congr
  filter_upwards with y
  simp only [high,pow_one,time_T]; ring

end Planar.MT
