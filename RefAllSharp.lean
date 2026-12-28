import RefAllShape
import RefAllMap
import RefAll

/-! Attainment of the centered exponential bound on an actual
Euclidean density, simultaneously over all admissible exponents. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.Ref
open Dimension Center ND
variable {n : ℕ} {s α : ℝ}

def exampleLaw (n : ℕ) (s : ℝ) : Space n → ℝ := cone s (peak n s)

theorem cone_normalizes (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (exampleLaw n s) ∧ (∫ x, exampleLaw n s x) = 1 := by
  have ht := congrArg (fun m : Measure ℝ => m univ) (cone_map hn hs)
  simp only [Measure.map_apply (cone_meas _ _ _) MeasurableSet.univ,
    Measure.map_apply (W_measurable _ _) MeasurableSet.univ,
    preimage_univ,measure_univ,sampling,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at ht
  have hp : 0 ≤ᵐ[volume] exampleLaw n s :=
    Eventually.of_forall (cone_nonneg s (peak_pos hs))
  have hi : Integrable (exampleLaw n s) := by
    refine ⟨(cone_continuous _ _ _).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    exact ht.trans_lt ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  have he := (ofReal_integral_eq_lintegral_ofReal hi hp).trans ht
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),ENNReal.toReal_one] using
    congrArg ENNReal.toReal he

theorem cone_law (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Law s (exampleLaw n s) := by
  obtain ⟨hi,he⟩ := cone_normalizes hn hs
  have hd := peak_pos hs
  refine ⟨cone_nonneg _ hd,hi,he,(cone_continuous _ _ _).upperSemicontinuous,
    cone_positive n hd,?_,cone_negative n hd⟩
  intro hz
  subst s
  exact cone_log n hd

theorem cone_integral (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    {φ : ℝ → ℝ} (hm : Measurable φ) :
    (∫ x, φ (information (exampleLaw n s) x) ∂sampling (exampleLaw n s)) =
    (∫ y, φ (W n s y) ∂cube n) := by
  unfold exampleLaw
  rw [← integral_map (cone_meas _ _ _).aemeasurable hm.aestronglyMeasurable,
    cone_map hn hs, integral_map (W_measurable _ _).aemeasurable hm.aestronglyMeasurable]

theorem cone_mean (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ x, information (exampleLaw n s) x ∂sampling (exampleLaw n s)) = mu n s :=
  (cone_integral hn hs measurable_id).trans (W_mean hs)

theorem cone_sharp (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    let f := exampleLaw n s
    let m := ∫ x, information f x ∂sampling f
    (∫ x, Real.exp (α*(information f x-m)) ∂sampling f) =
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  dsimp only
  rw [cone_mean hn hs]
  exact (cone_integral hn hs (show Measurable (fun t => Real.exp (α*(t-mu n s)))
    by fun_prop)).trans (all_centered hs ha)

theorem all_sharp (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ∃ f : Space n → ℝ, Law s f ∧ Continuous f ∧ (∀ x, f (-x) = f x) ∧
    (sampling f).map (information f) = (cube n).map (W n s) ∧
    ∀ α : ℝ, α < min (1+s) (1+(n:ℝ)*s) →
      (∫ x, Real.exp (α*(information f x-∫ y, information f y ∂sampling f)) ∂sampling f) =
        Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) :=
  ⟨exampleLaw n s, cone_law hn hs, cone_continuous n _ _,
    fun x => by simp [exampleLaw,cone], cone_map hn hs, fun _ ha => cone_sharp hn hs ha⟩

end Planar.Ref
