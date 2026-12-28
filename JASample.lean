import JABase
import QLJac
import Mathlib.Probability.CDF

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


open ProbabilityTheory

def quantile (P : Measure ℝ) (u : ℝ) :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf P x} else 0

theorem quantile_le {P : Measure ℝ} {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    quantile P u ≤ x ↔ u ≤ cdf P x := by
  rw [quantile,if_pos hu]
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atBot P).eventually (gt_mem_nhds hu.1)).exists
  have hb : BddBelow {z | u ≤ cdf P z} :=
    ⟨y,fun z hz => le_of_not_gt fun h =>
      not_lt_of_ge ((show u ≤ cdf P z from hz).trans (monotone_cdf P h.le)) hy⟩
  obtain ⟨z,hz⟩ := ((tendsto_cdf_atTop P).eventually (lt_mem_nhds hu.2)).exists
  have hn : {z | u ≤ cdf P z}.Nonempty := ⟨z,hz.le⟩
  refine ⟨fun h => ?_,fun hx => csInf_le hb hx⟩
  have ht : Tendsto (cdf P) (𝓝[>] x) (𝓝 (cdf P x)) :=
    ((cdf P).right_continuous x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨s,hs,hs'⟩ := exists_lt_of_csInf_lt hn (h.trans_lt hw)
  exact (show u ≤ cdf P s from hs).trans (monotone_cdf P hs'.le)

theorem quantile_meas (P : Measure ℝ) : Measurable (quantile P) := by
  apply measurable_of_Iic
  intro x
  have h : quantile P ⁻¹' Iic x = (Ioo (0:ℝ) 1 ∩ Iic (cdf P x)) ∪
      (Ioo (0:ℝ) 1)ᶜ ∩ ((fun _ : ℝ => 0) ⁻¹' Iic x) := by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · simp [hu,quantile_le hu]
    simp [quantile,hu]
  rw [h]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iic))

theorem quantile_mp (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (quantile P) unitM P := by
  haveI : IsProbabilityMeasure unitM := ⟨by simp [unitM,Real.volume_Ioo]⟩
  refine ⟨quantile_meas P,Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  have h₁ : (quantile P ⁻¹' Iic x) ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (cdf P x) := by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1 <;> simp [hu,quantile_le]
  have h₂ : Ioc (0:ℝ) 1 ∩ Iic (cdf P x) = Ioc 0 (cdf P x) := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (cdf_le_one _ _)⟩,h.2⟩⟩
  rw [Measure.map_apply (quantile_meas P) measurableSet_Iic,unitM,
    Measure.restrict_apply ((quantile_meas P) measurableSet_Iic), h₁,
    measure_congr (Ioo_ae_eq_Ioc.inter (ae_eq_refl (Iic (cdf P x)))),h₂,Real.volume_Ioc,sub_zero,ofReal_cdf]

def take (b e : ℝ) := quantile (law b) (Real.exp (-e))
def score (b e : ℝ) := take b e - b
def out (b e : ℝ) := take b e ^ b

theorem take_mp (_hb : 0 < b) : MeasurePreserving (take b) CX.noise (law b) :=
  (quantile_mp _).comp ⟨by fun_prop,QL.exp_map⟩

theorem score_mp (hb : 0 < b) : MeasurePreserving (score b) CX.noise (center b) :=
  (show MeasurePreserving (fun x => x-b) (law b) (center b) from ⟨by fun_prop,rfl⟩).comp (take_mp hb)

end Planar.JA
