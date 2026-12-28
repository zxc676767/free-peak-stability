import QPBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


/-- Gamma input with unit rate. A zero shape denotes the deterministic zero. -/
def density (b x : ℝ) := Real.exp (-x) * x^(b-1) / Real.Gamma b
def law (b : ℝ) : Measure ℝ :=
  if 0 < b then (volume.restrict (Ioi (0:ℝ))).withDensity
    (fun x => ENNReal.ofReal (density b x)) else Measure.dirac 0
def center (b : ℝ) := (law b).map (fun x => x-b)

theorem density_meas (b : ℝ) : Measurable (density b) := by unfold density;fun_prop
theorem density_pos (hb : 0 < b) (hx : 0 < x) : 0 < density b x := by
  unfold density;positivity
theorem law_eq (hb : 0 < b) :
    law b = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun x => ENNReal.ofReal (density b x)) := if_pos hb

theorem integral_density (hb : 0 < b) : (∫ x in Ioi (0:ℝ), density b x) = 1 := by
  unfold density
  rw [integral_div,← Real.Gamma_eq_integral hb,div_self (Real.Gamma_pos_of_pos hb).ne']

theorem density_int (hb : 0 < b) : IntegrableOn (density b) (Ioi (0:ℝ)) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (integral_density hb))

instance law_prob (b : ℝ) : IsProbabilityMeasure (law b) := by
  by_cases hb : 0 < b
  · constructor
    rw [law_eq hb,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (density_int hb) ?_,integral_density hb,ENNReal.ofReal_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (density_pos hb hx).le
  simp only [law,if_neg hb];infer_instance

instance center_prob (b : ℝ) : IsProbabilityMeasure (center b) :=
  isProbabilityMeasure_map (by fun_prop : Measurable (fun x : ℝ => x-b)).aemeasurable

theorem law_positive (hb : 0 < b) : ∀ᵐ x ∂law b, 0 < x := by
  rw [law_eq hb]
  exact (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

@[simp] theorem law_zero : law 0 = Measure.dirac 0 := by simp [law]
@[simp] theorem center_zero : center 0 = Measure.dirac 0 := by simp [center]

end Planar.JA
