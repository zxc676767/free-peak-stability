import CenterModelLaw

/-! Independence and exponential tails of the summands in the reference
law, expressed as factorization of arbitrary measurable rectangles. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Center
variable {n : ℕ} {s t r : ℝ}

theorem independent_rectangles (s : ℝ) (A : Fin n → Set ℝ) :
    (cube n).real {x | ∀ i : Fin n, -Real.log (x i) / rate s i ∈ A i} =
      ∏ i : Fin n, unitM.real {x | -Real.log x / rate s i ∈ A i} := by
  have hu : IsProbabilityMeasure unitM := by
    constructor
    simp [unitM,Real.volume_Ioo]
  have he : {x : Fin n → ℝ | ∀ i : Fin n, -Real.log (x i) / rate s i ∈ A i} =
      Set.univ.pi (fun i => {x : ℝ | -Real.log x / rate s i ∈ A i}) := by
    ext x
    simp only [Set.mem_pi,mem_setOf_eq,mem_univ,forall_const]
  rw [he,cube,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem exponential_tail (hr : 0 < r) (ht : 0 ≤ t) :
    unitM.real {x | t < -Real.log x / r} = Real.exp (-r*t) := by
  have hu := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht)
  have hl := Real.exp_pos (-r*t)
  have he : {x : ℝ | t < -Real.log x / r} ∩ Ioo (0:ℝ) 1 = Ioo 0 (Real.exp (-r*t)) := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_Ioo,lt_div_iff₀ hr]
    constructor
    · rintro ⟨h,hx,_⟩
      exact ⟨hx,(Real.log_lt_iff_lt_exp hx).mp (by linarith)⟩
    · rintro ⟨hx,hy⟩
      have h := (Real.log_lt_iff_lt_exp hx).mpr hy
      exact ⟨by linarith, hx, hy.trans_le hu⟩
  rw [unitM,measureReal_restrict_apply' measurableSet_Ioo,he,
    Real.volume_real_Ioo,sub_zero,max_eq_left hl.le]

theorem joint_tail (hs : 0 < s) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (cube n).real {x | ∀ i : Fin n, a i < -Real.log (x i) / rate s i} =
      ∏ i : Fin n, Real.exp (-rate s i * a i) := by
  apply (independent_rectangles s (fun i => Ioi (a i))).trans
  exact Finset.prod_congr rfl fun i _ => exponential_tail (rate_pos hs i) (ha i)

end Planar.Center
