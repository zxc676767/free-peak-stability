import RefAll

/-! The least rate is the exact endpoint of the exponential moment
domain. The critical factor already contains a divergent reciprocal. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open Center
variable {n : ℕ} {s α : ℝ}

theorem least_rate (hn : 0 < n) (s : ℝ) :
    ∃ i : Fin n, rate s i = min (1+s) (1+(n:ℝ)*s) := by
  rcases le_total (1+s) (1+(n:ℝ)*s) with h|h
  · exact ⟨⟨0,hn⟩, by simp [rate,min_eq_left h]⟩
  · refine ⟨⟨n-1, Nat.sub_lt hn one_pos⟩,?_⟩
    have hc : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    simp only [rate,hc,min_eq_right h]

theorem critical (hs : 0 < 1+(n:ℝ)*s) (i : Fin n) (hi : rate s i ≤ α) :
    ¬Integrable (fun x => Real.exp (α*(W n s x-mu n s))) (cube n) := by
  intro h
  have he : Integrable (fun x => Real.exp (α*W n s x)) (cube n) := by
    refine (h.const_mul (Real.exp (α*mu n s))).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hn : Integrable (fun t : ℝ => t ^ (-1:ℝ)) unitM := by
    rw [← cube_coord i, integrable_map_measure
      (show Measurable (fun t : ℝ => t ^ (-1:ℝ)) by fun_prop).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable]
    apply he.mono' (show Measurable (fun x : Fin n → ℝ => (x i)^(-1:ℝ)) by
      fun_prop).aestronglyMeasurable
    filter_upwards [cube_support n,W_nonneg hs] with x hx hx'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hx i).1.le _),
        Real.rpow_def_of_pos (hx i).1,Real.exp_le_exp,mul_neg_one]
    have hs' : -Real.log (x i)/rate s i ≤ W n s x := by
      apply Finset.single_le_sum _ (Finset.mem_univ i)
      exact fun j _ => div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos (hx j).1.le (hx j).2.le)) (rate_pos hs j).le
    have hr := (div_le_iff₀ (rate_pos hs i)).mp hs'
    rw [mul_comm] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right hi hx')
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hn)

theorem all_domain (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (fun x => Real.exp (α*(W n s x-mu n s))) (cube n) ↔
      α < min (1+s) (1+(n:ℝ)*s) := by
  refine ⟨fun h => ?_,all_integrable hs⟩
  obtain ⟨i,hi⟩ := least_rate hn s
  exact lt_of_not_ge fun hh => critical hs i (hi.trans_le hh) h

end Planar.Ref
