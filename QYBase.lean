import MinusBase
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

/- The quantile is defined by the ordinary weak CDF. The uniform input
is allowed to create atoms, including atoms at the endpoints. -/

def quantile (μ : Measure ℝ) (p : ℝ) := sInf {x | p ≤ μ.real (Iic x)}

theorem quantile_uniform (hm : Measurable f) (hc : ContinuousOn f (Ioo 0 1))
    (ha : AntitoneOn f (Ioo 0 1)) (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile (unitM.map f) (1-u) = f u := by
  have e (y : ℝ) : (unitM.map f).real (Iic y) =
      volume.real ((f ⁻¹' Iic y) ∩ Ioo 0 1) := by
    rw [map_measureReal_apply hm measurableSet_Iic,unitM,measureReal_restrict_apply'
      measurableSet_Ioo]
  unfold quantile
  apply IsLeast.csInf_eq
  constructor
  · change 1-u ≤ (unitM.map f).real (Iic (f u))
    rw [e]
    have hs : Ioo u 1 ⊆ (f ⁻¹' Iic (f u)) ∩ Ioo 0 1 := by
      intro x hx
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans hx.1,hx.2⟩
      exact ⟨ha hu hx' hx.1.le,hx'⟩
    refine le_trans ?_ (measureReal_mono hs
      (ne_of_lt ((measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Ioo];exact ENNReal.ofReal_lt_top))))
    rw [Real.volume_real_Ioo]
    exact le_max_left _ _
  · intro y hy
    change 1-u ≤ (unitM.map f).real (Iic y) at hy
    rw [e] at hy
    change f u ≤ y
    apply le_of_not_gt
    intro h
    have hh : ∀ᶠ v in 𝓝[>] u, y < f v ∧ v < 1 :=
      ((hc.continuousAt (isOpen_Ioo.mem_nhds hu)).eventually (lt_mem_nhds h) |>.and
        (gt_mem_nhds hu.2)).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,⟨hv,hv'⟩,huv⟩ := (hh.and self_mem_nhdsWithin).exists
    have hvu : v ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans huv,hv'⟩
    have hs : (f ⁻¹' Iic y) ∩ Ioo 0 1 ⊆ Ioo v 1 := by
      intro t ht
      exact ⟨lt_of_not_ge (fun he => not_le_of_gt (hv.trans_le (ha ht.2 hvu he)) ht.1),ht.2.2⟩
    have hi := hy.trans (measureReal_mono hs (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hv'.le)] at hi
    exact not_le_of_gt (sub_lt_sub_left (show u < v from huv) 1) hi

def V (q u : ℝ) := u^(1/(q+1))

def piLaw (q : ℝ) := unitM.map (V q)

theorem V_meas (q : ℝ) : Measurable (V q) := measurable_id.pow_const _

theorem V_mem (hq : 0 < q) (hu : u ∈ Ioo (0:ℝ) 1) : V q u ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by positivity)⟩

theorem piLaw_prob (q : ℝ) : IsProbabilityMeasure (piLaw q) := by
  letI : IsProbabilityMeasure unitM := by constructor; simp [unitM, Real.volume_Ioo]
  exact isProbabilityMeasure_map (V_meas q).aemeasurable

theorem piLaw_support (hq : 0 < q) : ∀ᵐ t ∂piLaw q, t ∈ Ioo (0:ℝ) 1 := by
  rw [piLaw,ae_map_iff (V_meas q).aemeasurable
    (show MeasurableSet {x | x ∈ Ioo (0:ℝ) 1} from measurableSet_Ioo)]
  exact (ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono fun _ h => V_mem hq h

end Planar.QY

