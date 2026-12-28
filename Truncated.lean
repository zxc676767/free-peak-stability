import PlusMoment

/-! The unique truncation parameter for (8.9). We use the mean of t,
the complement of the mean of 1-t in the theorem. No division by q-1
is used in the q=1 branch. -/
noncomputable section
open MeasureTheory Set
namespace Planar

def tailRatio (q b : ℝ) : ℝ := tailPow (q+1) b / tailPow q b

variable {q a b d : ℝ}

theorem pow_cont_pos (q b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => t^(q-2)) (Icc a b) :=
  continuousOn_id.rpow_const (fun _ ht => Or.inl (ha.trans_le ht.1).ne')

theorem tailPow_cont (q : ℝ) : ContinuousOn (tailPow q) (Ioo (0:ℝ) 1) := by
  by_cases h : q = 1
  · subst q
    exact ((continuousOn_id.log (fun _ ht => ht.1.ne')).neg).congr
      (fun _ hb => tailPow_one hb)
  · have hi : ContinuousOn (fun x : ℝ => x^(q-1)) (Ioo (0:ℝ) 1) :=
      continuousOn_id.rpow_const (fun _ ht => Or.inl ht.1.ne')
    exact ((continuousOn_const.sub hi).div_const _).congr (fun _ hb => tailPow_ne hb h)

theorem tailPow_pos (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : 0 < tailPow q b := by
  exact intervalIntegral.integral_pos hb.2 (pow_cont_pos q 1 hb.1)
    (fun _ ht => Real.rpow_nonneg (hb.1.trans ht.1).le _)
    ⟨b,left_mem_Icc.mpr hb.2.le,Real.rpow_pos_of_pos hb.1 _⟩

theorem tailRatio_cont (q : ℝ) : ContinuousOn (tailRatio q) (Ioo (0:ℝ) 1) :=
  (tailPow_cont (q+1)).div (tailPow_cont q) (fun _ ht => (tailPow_pos q ht).ne')

theorem tailPow_lower (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    b*tailPow q b < tailPow (q+1) b := by
  rw [tailPow,← intervalIntegral.integral_const_mul, tailPow]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb.2
    (continuousOn_const.mul (pow_cont_pos q 1 hb.1)) (pow_cont_pos (q+1) 1 hb.1)
  · intro t ht
    have h := hb.1.trans ht.1
    rw [show q+1-2 = q-2+1 by ring, Real.rpow_add_one h.ne', mul_comm _ t]
    exact mul_le_mul_of_nonneg_right ht.1.le (Real.rpow_nonneg h.le _)
  · exact ⟨1,right_mem_Icc.mpr hb.2.le,by simpa using hb.2⟩

theorem tailRatio_lower (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) : b < tailRatio q b :=
  (lt_div_iff₀ (tailPow_pos q hb)).mpr (tailPow_lower q hb)

theorem tailPow_split (q : ℝ) (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a < b) :
    tailPow q a = (∫ t in a..b, t^(q-2)) + tailPow q b := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((pow_cont_pos q b ha).intervalIntegrable_of_Icc hab.le)
    ((pow_cont_pos q 1 hb.1).intervalIntegrable_of_Icc hb.2.le)).symm

theorem tailRatio_strict (q : ℝ) : StrictMonoOn (tailRatio q) (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have h : (∫ t in a..b, t^(q+1-2)) ≤ b * (∫ t in a..b, t^(q-2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab.le
      ((pow_cont_pos (q+1) b ha.1).intervalIntegrable_of_Icc hab.le)
      (((pow_cont_pos q b ha.1).intervalIntegrable_of_Icc hab.le).const_mul _)
    intro t ht
    have ht' := ha.1.trans_le ht.1
    rw [show q+1-2 = q-2+1 by ring,Real.rpow_add_one ht'.ne',mul_comm _ t]
    exact mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg ht'.le _)
  have hi : 0 < ∫ t in a..b, t^(q-2) :=
    intervalIntegral.integral_pos hab (pow_cont_pos q b ha.1)
      (fun _ ht => Real.rpow_nonneg (ha.1.trans ht.1).le _)
      ⟨a,left_mem_Icc.mpr hab.le, Real.rpow_pos_of_pos ha.1 _⟩
  apply (div_lt_div_iff₀ (tailPow_pos q ha) (tailPow_pos q hb)).mpr
  rw [tailPow_split _ ha.1 hb hab, tailPow_split q ha.1 hb hab]
  linarith only [mul_lt_mul_of_pos_right (tailPow_lower q hb) hi,
    mul_le_mul_of_nonneg_right h (tailPow_pos q hb).le]

theorem tailPow_log_lower (hu : q ≤ 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    -Real.log b ≤ tailPow q b := by
  rw [← tailPow_one hb]
  apply intervalIntegral.integral_mono_on hb.2.le
    ((pow_cont_pos 1 1 hb.1).intervalIntegrable_of_Icc hb.2.le)
    ((pow_cont_pos q 1 hb.1).intervalIntegrable_of_Icc hb.2.le)
  intro t ht
  exact Real.rpow_le_rpow_of_exponent_ge (hb.1.trans_le ht.1) ht.2 (by linarith)

/-- An explicit small endpoint for the intermediate value theorem. -/
theorem tailRatio_small (hq : 0 < q) (hu : q ≤ 1) (hd : 0 < d) :
    ∃ a ∈ Ioo (0:ℝ) 1, tailRatio q a ≤ d := by
  let a := Real.exp (-(1/(d*q)))
  have ha : a ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))⟩
  refine ⟨a,ha,(div_le_iff₀ (tailPow_pos q ha)).mpr ?_⟩
  have hl := tailPow_log_lower hu ha
  rw [show Real.log a = -(1/(d*q)) from Real.log_exp _, neg_neg] at hl
  rw [tailPow_next ha hq]
  calc
    _ ≤ 1/q := div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.1.le _)) hq.le
    _ = d*(1/(d*q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hd.le

theorem tailRatio_unique (hq : 0 < q) (hu : q ≤ 1) (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃! b : ℝ, b ∈ Ioo (0:ℝ) 1 ∧ tailRatio q b = d := by
  obtain ⟨a,ha,hl⟩ := tailRatio_small hq hu hd.1
  have had := (tailRatio_lower q ha).trans_le hl
  have hs : Icc a d ⊆ Ioo (0:ℝ) 1 := fun _ ht => ⟨ha.1.trans_le ht.1,ht.2.trans_lt hd.2⟩
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc had.le ((tailRatio_cont q).mono hs)
    (show d ∈ Icc (tailRatio q a) (tailRatio q d) from ⟨hl,(tailRatio_lower q hd).le⟩)
  exact ⟨b,⟨hs hb,he⟩,fun _ h => (tailRatio_strict q).injOn h.1 (hs hb) (h.2.trans he.symm)⟩

theorem tailRatio_complement (q : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    (∫ t in b..(1:ℝ), (1-t)*t^(q-2)) / (∫ t in b..(1:ℝ), t^(q-2)) =
    1-tailRatio q b := by
  have h : (∫ t in b..(1:ℝ), (1-t)*t^(q-2)) = tailPow q b - tailPow (q+1) b := by
    rw [tailPow,tailPow,← intervalIntegral.integral_sub
      ((pow_cont_pos q 1 hb.1).intervalIntegrable_of_Icc hb.2.le)
      ((pow_cont_pos (q+1) 1 hb.1).intervalIntegrable_of_Icc hb.2.le)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb.2.le] at ht
    change (1-t)*t^(q-2) = t^(q-2)-t^(q+1-2)
    rw [show q+1-2=q-2+1 by ring, Real.rpow_add_one (hb.1.trans_le ht.1).ne']
    ring
  rw [h,← tailPow,sub_div,div_self (tailPow_pos q hb).ne',tailRatio]

end Planar

