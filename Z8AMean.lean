import Z8ASupport
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z8A
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ} {x y z a b p q t u v : ℝ}

open JA CX

theorem noise_strict : ∀ᵐ x ∂noise, 0 < x := by
  rw [noise,← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume))]
  exact (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))

theorem mean (hn : 0 < n) (h : Law 0 f) :
    Integrable (fun x => Q f (-x)) noise ∧ (∫ x, Q f (-x) ∂noise) = 0 := by
  letI := prob h
  letI := h.sampling_prob
  have hm : MeasurePreserving (fun x => Q f (-x)) noise (law f) :=
    (quantile_mp _).comp ⟨by fun_prop,QL.exp_map⟩
  obtain ⟨hi,_,_⟩ := h.moments hn (by norm_num : 0 < 1+(n:ℝ)*0)
  have hu : AEMeasurable (QC.standardized f) (sampling f) := (std_meas h).aemeasurable
  have hy : Integrable (QC.standardized f) (sampling f) :=
    (hi.sub (integrable_const _)).div_const _
  constructor
  · have he : Integrable id (law f) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hu).mpr hy
    exact (hm.integrable_comp measurable_id.aestronglyMeasurable).mpr he
  · change (∫ x, id (Q f (-x)) ∂noise) = 0
    rw [← integral_map (f:=id) hm.measurable.aemeasurable measurable_id.aestronglyMeasurable,
      hm.map_eq,law,integral_map hu measurable_id.aestronglyMeasurable]
    simp only [id,QC.standardized]
    rw [integral_div,integral_sub hi (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul,BL.mean,sub_self,zero_div]

theorem centroid (hn : 0 < n) (h : Law 0 f) (hv : 0 < BL.variance f) (ht : 0 ≤ t) :
    Real.exp (-1) ≤ QC.cdf f t := by
  obtain ⟨a,ha⟩ := support h hv
  obtain ⟨hi,he⟩ := mean hn h
  have hl : Integrable (fun x : ℝ => -x) noise := noise_first.neg
  have hl' : Integrable (fun x : ℝ => -x+1) noise := hl.add (integrable_const _)
  have hs := hl'.const_mul a
  have hm : (∫ x : ℝ, Q f (-1) + a * (-x+1) ∂noise) ≤ ∫ x, Q f (-x) ∂noise :=
    integral_mono_ae ((integrable_const _).add hs) hi
      (noise_strict.mono fun x hx => ha (-x) (neg_neg_of_pos hx))
  rw [he,integral_add (integrable_const _) hs,integral_const,measureReal_univ_eq_one,
    one_smul,integral_const_mul,integral_add hl (integrable_const _),
    integral_neg,noise_mean,integral_const,measureReal_univ_eq_one,one_smul] at hm
  apply (qle h (exp_mem (by norm_num : (-1:ℝ) < 0)) t).mp
  change Q f (-1) ≤ t
  linarith

theorem mean_lower (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) :
    Real.exp (-1) ≤ QC.cdf f 0 := centroid hn hf hv le_rfl

end Planar.Z8A