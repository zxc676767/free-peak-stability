import BPDominance

/-! Explicit law of the lifted sum and the joint survival probabilities of its summands. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

theorem Z_density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hx : Measurable X) :
    (μ.prod noise).map (Z X) = volume.withDensity (fun y => ENNReal.ofReal (p μ X y)) := by
  have hZ : Measurable (Z X) := (hx.comp measurable_fst).add measurable_snd
  ext A hA
  have hm : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hA
  have hi : Integrable (A.indicator (1 : ℝ → ℝ) ∘ Z X) (μ.prod noise) := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp hZ).aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Function.comp_apply,indicator,Pi.one_apply]
    split <;> simp
  have he : ((μ.prod noise).map (Z X)).real A = ∫ y in A, p μ X y := by
    rw [← integral_indicator_one hA,integral_map hZ.aemeasurable hm.aestronglyMeasurable,
      ← CX.weighted hx hm hi,← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with y
    simp [indicator]
  rw [← ofReal_measureReal,he,withDensity_apply _ hA]
  exact ofReal_integral_eq_lintegral_ofReal (p_int μ hx).integrableOn
    (Eventually.of_forall (p_nonneg μ X))

theorem Z₀_density (hs : 0 < 1+(n:ℝ)*s) :
    ((cube n).prod noise).map (Z (W n s)) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun y =>
        ENNReal.ofReal (Real.exp (-y) * T s y^n / moment n (T s) 0)) := by
  rw [Z_density _ (W_measurable n s)]
  ext A hA
  rw [withDensity_apply _ hA,withDensity_apply _ hA,Measure.restrict_restrict hA,
    ← lintegral_indicator hA,← lintegral_indicator (hA.inter measurableSet_Ioi)]
  apply lintegral_congr_ae
  filter_upwards [ae_ne_real 0] with y hy
  rcases lt_or_gt_of_ne hy with h|h
  · simp [indicator,p_zero (Ref.W_nonneg hs) h,not_lt.mpr h.le]
  · by_cases ha : y ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem (show y ∈ A ∩ Ioi 0 from ⟨ha,h⟩),p₀_formula hs h]
    · rw [indicator_of_not_mem ha,
        indicator_of_not_mem (show y ∉ A ∩ Ioi 0 from fun hh => ha hh.1)]

theorem noise_survival (hx : 0 ≤ x) : noise.real (Ioi x) = Real.exp (-x) := by
  rw [← integral_indicator_one measurableSet_Ioi,noise_int]
  have e : (fun t : ℝ => Real.exp (-t)*(Ioi x).indicator 1 t) =
      (Ioi x).indicator (fun t => Real.exp (-t)) := by
    ext t; simp [indicator]
  rw [e,integral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset
    (show Ioi x ⊆ Ici (0:ℝ) from fun _ ht => hx.trans (le_of_lt ht)),integral_exp_neg_Ioi]

theorem Z₀_joint_tail (hs : 0 < 1+(n:ℝ)*s) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : 0 ≤ x) :
    ((cube n).prod noise).real
      {z | (∀ i : Fin n, a i < -Real.log (z.1 i) / rate s i) ∧ x < z.2} =
      (∏ i, Real.exp (-rate s i * a i)) * Real.exp (-x) := by
  change ((cube n).prod noise).real
    ({w | ∀ i : Fin n, a i < -Real.log (w i) / rate s i} ×ˢ Ioi x) = _
  rw [measureReal_prod_prod,Ref.joint_tail hs a ha,noise_survival hx]

end Planar.BP

