import Cubic

/-! A finite-interval exhaustion for the tail of the regularized Mellin
integral. Track integrability as well as the actual value. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.MellinCap

theorem tail_power {p : ℝ} (hp : p < 0) :
    IntegrableOn (fun t : ℝ => t^(p-1)) (Ioi 1) ∧
      (∫ t in Ioi (1:ℝ), t^(p-1)) = (-1)/p := by
  let S := fun n : ℕ => Ioc (1:ℝ) (n+1)
  let f := fun t : ℝ => t^(p-1)
  have hm : Monotone S := by
    intro n m hnm
    exact Ioc_subset_Ioc le_rfl (by exact_mod_cast Nat.succ_le_succ hnm)
  have hu : (⋃ n, S n) = Ioi 1 := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact hn.1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,ht,by linarith only [hn]⟩
  have hlo (n : ℕ) : 1 ≤ n+(1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpos (n : ℕ) : 0 < n+(1:ℝ) := zero_lt_one.trans_le (hlo n)
  have hfi (n : ℕ) : IntegrableOn f (S n) :=
    (intervalIntegral.intervalIntegrable_rpow
      (r:=p-1) (Or.inr (not_mem_uIcc_of_lt zero_lt_one (hpos n)))).1
  have he (n : ℕ) : (∫ t in S n, f t) = ((n+1:ℝ)^p-1)/p := by
    unfold f S
    rw [← intervalIntegral.integral_of_le (hlo n),integral_rpow
      (Or.inr ⟨by linarith,not_mem_uIcc_of_lt zero_lt_one (hpos n)⟩),
      sub_add_cancel,one_rpow]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact rpow_nonneg (zero_lt_one.trans ht).le _
  have hi : IntegrableOn f (Ioi 1) := by
    refine ⟨(measurable_id.pow_const (p-1)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,← hu,setLIntegral_iUnion_of_directed _ hm.directed_le]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := (-1)/p))
    have hn' : 0 ≤ᵐ[volume.restrict (S n)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact rpow_nonneg (zero_lt_one.trans ht.1).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) hn',he]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (by linarith only [rpow_nonneg (hpos n).le p])
      (inv_nonpos.mpr hp.le)
  refine ⟨hi,?_⟩
  change (∫ t in Ioi 1, f t) = _
  rw [← hu] at hi ⊢
  apply tendsto_nhds_unique (tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm hi)
  change Tendsto (fun n : ℕ => ∫ t in S n, f t) atTop (𝓝 ((-1)/p))
  rw [show (fun n : ℕ => ∫ t in S n, f t) = (fun n : ℕ => ((n+1:ℝ)^p-1)/p) from funext he]
  have ht : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have htp := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp ht
  simpa only [Function.comp_def,neg_neg,zero_sub] using (htp.sub_const 1).div_const p

end Planar.MellinCap
