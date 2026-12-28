import IBFLine
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IBF
open Dimension NP NJ KY LD
variable {n : ℕ} {A B K : Set (Space n)} {p x y : Space n}
  {a b t u : ℝ} {ℓ : Dual n} {ω : Dir n}

/-- The probability measure with density (n-1) x^(n-2) on (0,1), for n≥2. -/
def radial (n : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity
    (fun x => ENNReal.ofReal (((n-1:ℕ):ℝ)*x^(n-2)))

theorem radial_cdf (hn : 1<n) (ha : a∈Icc (0:ℝ) 1) :
    radial n (Iic a) = ENNReal.ofReal (a^(n-1)) := by
  let d := fun y : ℝ => ((n-1:ℕ):ℝ)*y^(n-2)
  have hh : IntervalIntegrable d volume 0 a :=
    (show Continuous d by unfold d; fun_prop).intervalIntegrable _ _
  have hd (x : ℝ) (_ : x ∈ uIcc (0:ℝ) a) :
      HasDerivAt (fun t : ℝ => t^(n-1)) (d x) x := by
    simpa only [d,Nat.sub_sub] using hasDerivAt_pow (n-1) x
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh
  rw [intervalIntegral.integral_of_le ha.1, zero_pow (by omega : n-1≠0),sub_zero] at he
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] d := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _)
  have hs : Iic a ∩ Ioc 0 1 = Ioc 0 a :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ha.2⟩⟩
  rw [radial,restrict_Ioo_eq_restrict_Ioc,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,hs,← ofReal_integral_eq_lintegral_ofReal hh.1 hnn,he]

theorem radial_ae (n : ℕ) : ∀ᵐ x ∂radial n, x ∈ Ioo (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem radial_probability (hn : 1<n) : IsProbabilityMeasure (radial n) := by
  constructor
  have he : (univ : Set ℝ) =ᵐ[radial n] Iic 1 := by
    filter_upwards [radial_ae n] with x hx
    exact propext ⟨fun _ => hx.2.le,fun _ => mem_univ x⟩
  rw [measure_congr he,radial_cdf hn ⟨zero_le_one,le_rfl⟩,one_pow,ENNReal.ofReal_one]

end Planar.IBF
