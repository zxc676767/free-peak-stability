import Z8ERegular
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}



open MeasureTheory QC Filter

theorem first_decr : Antitone first := by
  intro x y h
  obtain ⟨u,_,he⟩ := TZ.mvt h (fun t _ => first_deriv t)
  linarith only [he,mul_nonneg (second_nn u) (sub_nonneg.mpr h)]

theorem mills_left (t : ℝ) : mills (-t) = Phi t/phi t := by
  rw [mills,Phi_minus,sub_sub_cancel,phi,phi,TG.G_neg]

theorem top_left (t : ℝ) : (1-Phi t)*mills (-t) = top t := by
  rw [mills_left,top,←mul_div_assoc,mul_comm (1-Phi t)]

theorem top_right (t : ℝ) : Phi t*mills t = top t := by
  rw [mills,top,mul_div_assoc]

theorem jump_eq (t : ℝ) :
    max ((1-Phi t)*first (-t)) (Phi t*first t) = jump |t| := by
  have hu (u : ℝ) :
      max ((1-Phi u)*first (-u)) (Phi u*first u) = jump u := by
    unfold first jump
    congr 1
    · linarith only [congrArg (fun x => u*x) (top_left u)]
    linarith only [congrArg (fun x => u*x) (top_right u)]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,hu]
  rw [abs_of_nonpos h,←hu,Phi_minus,neg_neg,sub_sub_cancel,max_comm]

def slope (t u : ℝ) :=
  if u ≤ t then (1-Phi t)*first (-u) else -(Phi t*first u)

theorem jump_nn (t : ℝ) : 0 ≤ jump |t| := by
  rw [←jump_eq]
  exact (mul_nonneg (Phi_bounds _).1 (first_nn _)).trans (le_max_right _ _)

theorem slope_gap (t : ℝ) (h : x ≤ y) : slope t y - slope t x ≤ jump |t| := by
  have ht := sub_nonneg.mpr (Phi_bounds t).2
  have hv := (Phi_bounds t).1
  unfold slope
  split_ifs with h₁ h₂ h₃
  · rw [←jump_eq]
    exact (sub_le_self _ (mul_nonneg ht (first_nn _))).trans
      ((mul_le_mul_of_nonneg_left (first_decr (neg_le_neg h₁)) ht).trans (le_max_left _ _))
  · exact False.elim (h₂ (h.trans h₁))
  · exact (sub_nonpos.mpr ((neg_nonpos.mpr (mul_nonneg hv (first_nn _))).trans
      (mul_nonneg ht (first_nn _)))).trans (jump_nn _)
  rw [←jump_eq,sub_neg_eq_add]
  exact (add_le_of_nonpos_left (neg_nonpos.mpr (mul_nonneg hv (first_nn _)))).trans
    ((mul_le_mul_of_nonneg_left (first_decr (lt_of_not_ge h₃).le) hv).trans
      (le_max_right _ _))

theorem ordered_integral (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (ho : ∀ᵐ z ∂ν, z.1 ≤ z.2) (t : ℝ) :
    ∫ z, slope t z.2 - slope t z.1 ∂ν ≤ jump |t| := by
  by_cases hi : Integrable (fun z => slope t z.2 - slope t z.1) ν
  · have h := integral_mono_ae hi (integrable_const (jump |t|))
      (ho.mono (fun _ he => slope_gap t he))
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  rw [integral_undef hi]
  exact jump_nn t

end Planar.Z8E