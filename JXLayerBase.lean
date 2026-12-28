import JXDensity
import JXTaylorJet
import NDHeightFactor

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Dimension (Cn)

/-- The comparison law for the normalized negative-power layer formula.
At n = 1 this is the uniform measure. -/
def betaBase (n : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity
    (fun y => ENNReal.ofReal ((n:ℝ)*(1-y)^(n-1)))

theorem beta_support (n : ℕ) :
    ∀ᵐ t ∂betaBase n, t ∈ Ioc (0:ℝ) 1 := by
  have h : ae (betaBase n) ≤ ae unitM :=
    Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
  apply Eventually.filter_mono h
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  exact ⟨ht.1,ht.2.le⟩

theorem beta_tail (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) :
    betaBase n (Ici t) = ENNReal.ofReal ((1-t)^n) := by
  have h := mixed_tail (a:=0) ht.1 ht.2
    (d:=fun y => (n:ℝ)*(1-y)^(n-1)) (F:=fun y => 1-(1-y)^n)
    (by fun_prop)
    (fun y hy => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr hy.2) _))
    (fun y _ => by
      convert (((hasDerivAt_id' y).const_sub 1).pow n).const_sub 1 using 1
      ring) (w:=0) le_rfl
  simpa [mixed,betaBase,zero_pow hn.ne'] using h

theorem beta_prob (hn : 0 < n) : IsProbabilityMeasure (betaBase n) := by
  constructor
  have e : (univ : Set ℝ) =ᵐ[betaBase n] Ici 0 := by
    filter_upwards [beta_support n] with x hx
    exact propext ⟨fun _ => hx.1.le,fun _ => mem_univ x⟩
  rw [measure_congr e,beta_tail hn (left_mem_Icc.mpr zero_le_one)]
  simp

theorem beta_moment (hn : 0 < n) {p : ℝ} (hp : -1 < p) :
    Cn n p * (∫ t, t^p ∂betaBase n) = 1 := by
  have hmeas : Measurable (fun t : ℝ => (n:ℝ)*(1-t)^(n-1)) := by fun_prop
  have hh : (∫ t, t^p ∂betaBase n) = Cap.radial n 0 p := by
    rw [betaBase,integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),Cap.radial,zero_pow hn.ne',zero_add,
      Cap.shell,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (sub_nonneg.mpr hy.2.le) _)),smul_eq_mul]
    ring
  rw [hh,Cn,← Cap.falling_product,div_mul_eq_mul_div,Cap.radial_formula _ _ hp,base,
    mul_one,div_self (by positivity)]

end Planar.JX
