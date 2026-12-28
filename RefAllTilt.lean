import RefCDF

/-! Exponential weighting of a real distribution. Agreement of all
tilted cumulative masses determines the original measure even when
the weighted measures have infinite total mass. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.Ref
open Center

def weighted (μ : Measure ℝ) := μ.withDensity (fun t => ENNReal.ofReal (Real.exp t))

theorem cancel_weighted (μ : Measure ℝ) :
    (weighted μ).withDensity (fun t => ENNReal.ofReal (Real.exp (-t))) = μ := by
  rw [weighted, ← withDensity_mul μ (by fun_prop) (by fun_prop)]
  have h : (fun t => ENNReal.ofReal (Real.exp t)) *
      (fun t => ENNReal.ofReal (Real.exp (-t))) = (1 : ℝ → ℝ≥0∞) := by
    ext t
    simp only [Pi.mul_apply,Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]
  rw [h,withDensity_one]

theorem weighted_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X : Ω → ℝ}
    (hm : Measurable X) (y : ℝ) :
    weighted (μ.map X) (Iic y) =
      ∫⁻ x, ENNReal.ofReal (trunc y (X x)) ∂μ := by
  rw [weighted,withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic,
    lintegral_map ((Real.measurable_exp.ennreal_ofReal).indicator measurableSet_Iic) hm]
  apply lintegral_congr
  intro x
  simp [trunc,indicator,apply_ite ENNReal.ofReal]

variable {s : ℝ} {n : ℕ}

theorem weighted_W (n : ℕ) (s y : ℝ) :
    weighted ((cube n).map (W n s)) (Iic y) =
      ENNReal.ofReal (∫ x, trunc y (W n s x) ∂cube n) := by
  rw [weighted_cdf _ (W_measurable _ _)]
  exact (ofReal_integral_eq_lintegral_ofReal (trunc_integrable n s y)
    (Eventually.of_forall fun _ => indicator_nonneg (fun t _ => (Real.exp_pos t).le) _)).symm

theorem W_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∀ᵐ x ∂cube n, 0 < W n s x := by
  haveI : NeZero n := ⟨hn.ne'⟩
  filter_upwards [cube_support n] with x hx
  exact Finset.sum_pos (fun i _ => div_pos
    (neg_pos.mpr (Real.log_neg (hx i).1 (hx i).2)) (rate_pos hs i)) Finset.univ_nonempty

theorem weighted_W_zero (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) {y : ℝ} (hy : y ≤ 0) :
    weighted ((cube n).map (W n s)) (Iic y) = 0 := by
  rw [weighted_W,integral_eq_zero_of_ae,ENNReal.ofReal_zero]
  filter_upwards [W_pos hn hs] with x hx
  exact indicator_of_not_mem (show W n s x ∉ Iic y from not_le.mpr (hy.trans_lt hx)) _

theorem weighted_identifies {μ : Measure ℝ}
    (h : ∀ y, weighted μ (Iic y) = weighted ((cube n).map (W n s)) (Iic y)) :
    μ = (cube n).map (W n s) := by
  let ν := weighted ((cube n).map (W n s))
  have hf (a : ℝ) : ν (Iic a) < ⊤ := by
    unfold ν
    rw [weighted_W]
    exact ENNReal.ofReal_lt_top
  haveI : IsLocallyFiniteMeasure ν :=
    ⟨fun x => ⟨Iic (x+1),Iic_mem_nhds (by linarith),hf (x+1)⟩⟩
  have he : ν = weighted μ := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [← Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
      (hf a).ne, measure_diff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic
        ((h a).trans_lt (hf a)).ne,h a,h b]
  rw [← cancel_weighted μ,← he]
  exact cancel_weighted _

end Planar.Ref
