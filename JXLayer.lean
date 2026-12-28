import JXLayerBase
import JXLayerRaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JX
variable {n : ℕ} {a b c x y t : ℝ}


open Dimension
variable {s p : ℝ} {f : Space n → ℝ}

theorem beta_cdf (hn : 0 < n) (ht : t ∈ Ioo (0:ℝ) 1) :
    cdfL (betaBase n) t = 1-(1-t)^n := by
  letI := beta_prob hn
  rw [cdfL,← compl_Ici,measureReal_compl measurableSet_Ici,measureReal_univ_eq_one,
    Measure.real,beta_tail hn (Ioo_subset_Icc_self ht),ENNReal.toReal_ofReal
      (pow_nonneg (sub_nonneg.mpr ht.2.le) _)]

theorem bracket_bounds (h : Density s f) (hs : 0 < s) (hn : 0 < n)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ D s f t ^ n - (1-t)^n ∧ D s f t ^ n - (1-t)^n ≤ n*t := by
  letI := h.prob hs
  rw [D_pow hn]
  refine ⟨sub_nonneg.mpr (h.tail hs ht).1,?_⟩
  exact (sub_le_sub measureReal_le_one le_rfl).trans (h.D_tail hs ht).2

/-- Equation (8.3) in every positive dimension, including the negative
powers, with absolute integrability of the subtracted expression. -/
theorem layer_identity (h : Density s f) (hs : 0 < s) (hn : 0 < n) (hp : -1 < p) :
    IntegrableOn (fun t => t^(p-1)*(D s f t ^ n-(1-t)^n)) (Ioo (0:ℝ) 1) ∧
    Pn n (law s f) (1+p) - 1 =
      p*Cn n p * (∫ t in Ioo (0:ℝ) 1, t^(p-1)*(D s f t ^ n-(1-t)^n)) := by
  letI := h.prob hs
  letI := beta_prob hn
  have hl : ∀ t ∈ Ioo (0:ℝ) 1, (betaBase n).real (Iio t) ≤ n*t := by
    intro t ht
    rw [← cdfL,beta_cdf hn ht]
    exact (h.D_tail hs ht).2
  obtain ⟨hi,he⟩ := layer_raw (h.support hs) (fun _ ht => (h.tail hs ht).2) hp
  obtain ⟨hj,hb⟩ := layer_raw (beta_support n) hl hp
  have hz : (fun t => t^(p-1)*(D s f t ^ n-(1-t)^n)) =ᵐ[unitM]
      (fun t => t^(p-1)*cdfL (betaBase n) t - t^(p-1)*cdfL (law s f) t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    rw [D_pow hn,beta_cdf hn ht,cdfL,← compl_Ici,measureReal_compl measurableSet_Ici,
      measureReal_univ_eq_one]
    ring
  refine ⟨(hj.sub hi).congr hz.symm,?_⟩
  have hc := beta_moment hn hp
  rw [hb] at hc
  rw [Pn,add_sub_cancel_left,he,integral_congr_ae hz,integral_sub hj hi]
  linear_combination hc

end Planar.JX
