import NDLaw
import RefCDF

/-! Radial densities realizing the reference sum. Before normalization,
the information cost T is exactly the Euclidean norm on the positive set. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Ref
open Dimension

def cone (s d : ℝ) {n : ℕ} (x : Space n) :=
  d * if s = 0 then Real.exp (-‖x‖) else (max (1-s*‖x‖) 0)^(1/s)

variable {n : ℕ} {s d : ℝ} {x : Space n}

theorem cone_nonneg (s : ℝ) (hd : 0 < d) (x : Space n) : 0 ≤ cone s d x := by
  unfold cone
  split
  · positivity
  · exact mul_nonneg hd.le (Real.rpow_nonneg (le_max_right _ _) _)

theorem cone_continuous (n : ℕ) (s d : ℝ) : Continuous (@cone s d n) := by
  unfold cone
  by_cases h : s = 0
  · simp only [if_pos h]
    fun_prop
  simp only [if_neg h]
  apply continuous_const.mul
  apply Continuous.rpow_const (by fun_prop)
  intro x
  rcases le_total 0 s with hp|hp
  · exact Or.inr (by positivity)
  · exact Or.inl (ne_of_gt (lt_of_lt_of_le
      (sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hp (norm_nonneg x)) one_pos))
      (le_max_left _ _)))

theorem cone_pos (hd : 0 < d) : 0 < cone s d x ↔ 0 < 1-s*‖x‖ := by
  by_cases h : s = 0
  · simp [cone,h,hd,Real.exp_pos]
  rw [cone,if_neg h]
  constructor
  · contrapose!
    intro h₁
    rw [max_eq_right h₁,Real.zero_rpow (one_div_ne_zero h),mul_zero]
  · intro hp
    exact mul_pos hd (Real.rpow_pos_of_pos (hp.trans_le (le_max_left _ _)) _)

theorem cone_zero (s d : ℝ) (n : ℕ) : cone s d (0 : Space n) = d := by
  simp [cone]

theorem cone_cost (hd : 0 < d) (hx : 0 < cone s d x) :
    T s (Real.log (d / cone s d x)) = ‖x‖ := by
  have hp := (cone_pos hd).mp hx
  by_cases h : s = 0
  · rw [T,if_pos h,Real.log_div hd.ne' hx.ne',cone,if_pos h,
      Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [Real.log_div hd.ne' hx.ne',cone,if_neg h,max_eq_left hp.le,
    Real.log_mul hd.ne' (Real.rpow_pos_of_pos hp _).ne',sub_add_cancel_left,
    ND.transform_pow h (Real.rpow_pos_of_pos hp _),one_div, Real.rpow_inv_rpow hp.le h]
  field_simp

theorem cone_peak (n : ℕ) (s : ℝ) (hd : 0 < d) : M (@cone s d n) = d := by
  refine IsGreatest.csSup_eq ⟨⟨0,cone_zero _ _ _⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases hx : 0 < cone s d x
  · have hnn : 0 ≤ Real.log (d / cone s d x) :=
      (T_strict s).le_iff_le.mp (by rw [T_zero, cone_cost hd hx]; exact norm_nonneg x)
    exact (one_le_div hx).mp ((Real.log_nonneg_iff (div_pos hd hx)).mp hnn)
  · exact (not_lt.mp hx).trans hd.le

theorem cone_level (n : ℕ) (s : ℝ) (hd : 0 < d) (y : ℝ) :
    {x : Space n | information (cone s d) x ≤ y} ∩ positive (cone s d) =
      Metric.closedBall (0 : Space n) (T s y) := by
  ext x
  simp only [mem_inter_iff,positive,mem_setOf_eq,Metric.mem_closedBall,dist_zero_right,
    information,cone_peak n s hd]
  constructor
  · rintro ⟨h,hx⟩
    exact (cone_cost hd hx).symm.le.trans ((T_strict s).monotone h)
  intro h
  have hx : 0 < cone s d x := by
    apply (cone_pos hd).mpr
    by_cases hs : 0 < s
    · rw [T, if_neg hs.ne',le_div_iff₀ hs] at h
      linarith only [h,Real.exp_pos (-s*y)]
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs)
        (norm_nonneg x)).trans_lt one_pos)
  exact ⟨(T_strict s).le_iff_le.mp ((cone_cost hd hx).le.trans h),hx⟩

end Planar.Ref
