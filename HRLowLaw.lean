import HRLowCDF
import HDLower
import BLModel

/-! For any lower extremizer, the law of the unlifted information
under the sampling density is a gamma law conditioned by an upper cutoff. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

open HD

theorem low_distribution_succ {f : Space (n+1) → ℝ} (h : Law 0 f) (ha : 0 < a)
    (hp : ProfileOf f (BP.low 0 a)) :
    (sampling f).map (information f) = given (gammaSucc n) (Iic a) := by
  rw [(gamma_low n ha).2]
  let μ := Ref.weighted ((sampling f).map (information f))
  let ν := Ref.weighted (kernelLaw n (Ioc 0 a) (HD.G n a))
  let L := fun t : ℝ => ENNReal.ofReal (((min t a)^(n+1)) / (((n:ℝ)+1)*HD.G n a))
  have hc : Continuous L := ENNReal.continuous_ofReal.comp
    (((continuous_id.min continuous_const).pow (n+1)).div_const _)
  have hl : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [L,min_eq_left ha.le,zero_pow (Nat.succ_ne_zero _),zero_div,ENNReal.ofReal_zero]
      using (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have he (t) (ht : 0 < t) : μ (Iic t) = L t := by
    dsimp only [μ,L]
    rw [h.weighted_info,tilt_info h,hp t ht,lower_lift_zero n ha.le]
    simp [BP.low,Ref.T]
  have hf (t) : μ (Iic t) < ⊤ := by
    unfold μ
    rw [h.weighted_info]
    exact ENNReal.ofReal_lt_top
  have hw (t) : μ (Iic t) = ν (Iic t) := by
    rcases lt_or_ge 0 t with ht|ht
    · exact (he t ht).trans (low_weighted_cdf n ha ht).symm
    unfold ν
    rw [low_weighted_empty n ha ht]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← he y hy]
    exact measure_mono (Iic_subset_Iic.mpr (ht.trans (le_of_lt hy)))
  haveI : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨Iic (x+1),Iic_mem_nhds (by linarith),hf (x+1)⟩⟩
  have hmv : μ = ν := by
    apply Measure.ext_of_Ioc
    intro x y hxy
    rw [← Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr hxy.le) nullMeasurableSet_Iic
      (hf x).ne,measure_diff (Iic_subset_Iic.mpr hxy.le) nullMeasurableSet_Iic
        ((hw x).symm.trans_lt (hf x)).ne,hw x,hw y]
  rw [← Ref.cancel_weighted ((sampling f).map (information f))]
  change μ.withDensity _ = _
  rw [hmv]
  exact Ref.cancel_weighted _

theorem low_distribution (h : Law 0 f) (hn : 0 < n) (ha : 0 < a)
    (hp : ProfileOf f (BP.low 0 a)) :
    (sampling f).map (information f) = given (gammaSucc (n-1)) (Iic a) := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n => exact low_distribution_succ h ha hp

end Planar.HR
