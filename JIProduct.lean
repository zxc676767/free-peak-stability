import JGRaw
import JHLaw
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

open QP JH JG

abbrev coord (n : ℕ) : Space n ≃ᵐ Vec n := EuclideanSpace.measurableEquiv (Fin n)

def productExp (n : ℕ) (x : Space n) := ex n (coord n x)

theorem product_measure (n : ℕ) :
    MeasurePreserving (coord n) (sampling (productExp n)) (raw n) := by
  have h := EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  have hm := (coord n).measurable
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA,raw_density,sampling,withDensity_apply _ hA,
    withDensity_apply _ (hm hA),← lintegral_indicator hA,← lintegral_indicator (hm hA)]
  erw [← h.lintegral_comp ((ex_meas n).ennreal_ofReal.indicator hA)]
  apply lintegral_congr
  intro x
  rfl

theorem product_mass (n : ℕ) :
    Integrable (productExp n) ∧ (∫ x, productExp n x) = 1 := by
  have he : ∫⁻ x, ENNReal.ofReal (productExp n x) = 1 := by
    have hh := congrArg (fun μ : Measure (Vec n) => μ univ) (product_measure n).map_eq
    simpa only [Measure.map_apply (coord n).measurable MeasurableSet.univ,
      preimage_univ,sampling,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      measure_univ] using hh
  have hp : 0 ≤ᵐ[volume] productExp n := Eventually.of_forall fun _ => ex_nn _
  have hi : Integrable (productExp n) :=
    ⟨((ex_meas n).comp (coord n).measurable).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal hp,he];simp⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at he
  refine ⟨hi,?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)] using congrArg ENNReal.toReal he

theorem product_usc (n : ℕ) : UpperSemicontinuous (productExp n) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  rcases le_or_gt c 0 with hc|hc
  · have h : productExp n ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun _ => hc.trans (ex_nn _)
    rw [h];exact isClosed_univ
  have h : productExp n ⁻¹' Ici c =
      {x | 0 ≤ coord n x} ∩ {x | c ≤ Real.exp (-S n (coord n x))} := by
    ext x
    by_cases h : 0 ≤ coord n x <;> simp [productExp,ex,h,hc]
  rw [h]
  have hd : Continuous (coord n) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).continuous
  have hs : Continuous (S n) := by unfold S;fun_prop
  exact (isClosed_le continuous_const hd).inter
    (isClosed_le continuous_const (Real.continuous_exp.comp (hs.comp hd).neg))

theorem product_pos (x : Space n) : x ∈ positive (productExp n) ↔ 0 ≤ coord n x := by
  change 0 < ex n (coord n x) ↔ _
  by_cases h : 0 ≤ coord n x <;> simp [ex,h,Real.exp_pos]

theorem product_law (n : ℕ) : Law 0 (productExp n) := by
  obtain ⟨hi,hh⟩ := product_mass n
  refine ⟨fun _ => ex_nn _,hi,hh,product_usc n,fun h => (lt_irrefl _ h).elim,
    fun _ => ?_,fun h => (lt_irrefl _ h).elim⟩
  have hc : Convex ℝ (positive (productExp n)) := by
    intro x hx y hy a b ha hb _
    rw [product_pos]
    exact add_nonneg (smul_nonneg ha ((product_pos _).mp hx))
      (smul_nonneg hb ((product_pos _).mp hy))
  refine ⟨hc,?_⟩
  intro x hx y hy a b ha hb he
  have hm := (product_pos _).mp (hc hx hy ha hb he)
  have hs : S n (coord n (a • x+b • y)) = a*S n (coord n x)+b*S n (coord n y) := by
    change (∑ i, (a*x i+b*y i)) = a*(∑ i,x i)+b*(∑ i,y i)
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  simp only [productExp,ex,if_pos ((product_pos _).mp hx),if_pos ((product_pos _).mp hy),
    if_pos hm,Real.log_exp,hs,smul_eq_mul]
  linarith

end Planar.JI
