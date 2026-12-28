import JPRatios

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JP
open QP QB
variable {R T : Measure ℝ} {v w a b β : ℝ} {r n k m t j i : ℕ}

theorem third_bound (h : Rate r β) :
    ∃ C : ℝ, 0 < C ∧ ∀ j,
      |third r β j| ≤ C * offset r j * scale r β j := by
  obtain ⟨c,hc⟩ := (term_limit h).abs.bddAbove_range
  let C := max c 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C,hC,fun j => ?_⟩
  have hm (i : ℕ) (hi : i ∈ Finset.range j) :
      |term r β (width i)| ≤ C * (r*(width i:ℝ)) * scale r β j := by
    have hi' := Finset.mem_range.mp hi
    have hi₀ := width_pos i
    have hr := h.r_pos
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hw : (width i:ℝ) ≤ β*endAt r j := calc
      _ ≤ β * (r*(width i:ℝ)) := by
        nlinarith only [mul_le_mul_of_nonneg_right h.lower.le (Nat.cast_nonneg (α:=ℝ) (width i))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ h.pos.le
        have hh := (offset_strict hr).monotone (Nat.succ_le_succ hi'.le)
        rw [offset_succ r i] at hh
        exact_mod_cast ((Nat.le_add_left _ _).trans hh)
    have hg := (hc (mem_range_self i)).trans (le_max_left c 1)
    change |term r β (width i) / (Real.sqrt (width i))^3| ≤ C at hg
    have hw' : 0 < Real.sqrt (width i) := by positivity
    rw [abs_div,abs_of_pos (pow_pos hw' _),div_le_iff₀ (pow_pos hw' _),
      pow_succ _ 2,Real.sq_sqrt (Nat.cast_nonneg _),← mul_assoc] at hg
    exact hg.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) hr') hC.le)
      (Real.sqrt_le_sqrt hw) hw'.le (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hm).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,offset,Nat.cast_mul,Nat.cast_sum]

theorem prev_third (h : Rate r β) :
    Tendsto (fun j => third r β j / (scale r β j)^3) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := third_bound h
  have ht := (prev_limit h).const_mul (C/β)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) (fun j => ?_)
  have hl := scale_pos h j
  have hp := h.pos
  simp only [Function.comp_apply]
  rw [abs_div,abs_of_pos (pow_pos hl _)]
  refine (div_le_div_of_nonneg_right (hc j) (pow_pos hl _).le).trans_eq ?_
  field_simp
  ring

theorem third_limit (h : Rate r β) :
    Tendsto (fun j => third r β (j+1) / (scale r β j)^3) atTop
      (𝓝 ((v' r β)^3 * skew)) := by
  have ht := (prev_third h).add (((v_limit h).pow 3).mul (term_limit h))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with j
  have hw := width_pos j
  have hl := scale_pos h j
  rw [third,third,Finset.sum_range_succ,add_div,div_pow]
  field_simp
  ring

end Planar.JP
