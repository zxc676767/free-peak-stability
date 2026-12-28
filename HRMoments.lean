import HRLowLaw
import HRHighLaw
import HDLowFinal
import HDHighFinal

/-! Raw moments on the original spaces at both log-concave boundaries. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

open HD

theorem kernel_moment (j n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ioi 0)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun t => t^j) (kernelLaw n A b) ∧
    (∫ t, t^j ∂kernelLaw n A b) = (∫ t in A, w (n+j) t)/b := by
  have hh := ((w_cont n).measurable.div_const b).ennreal_ofReal
  have he : (fun t => (ENNReal.ofReal (w n t/b)).toReal • t^j) =ᵐ[volume.restrict A]
      (fun t => w (n+j) t / b) := by
    filter_upwards [ae_restrict_mem (μ:=volume) hA] with t ht
    have hp : 0 < t := hs ht
    rw [w,w,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,pow_add]
    ring
  have hi : Integrable (w (n+j)) (volume.restrict A) := (w_int _).mono_set hs
  rw [kernelLaw,integrable_withDensity_iff_integrable_smul' hh
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hh
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_congr_ae he,integral_div]
  exact ⟨(hi.div_const b).congr he.symm,rfl⟩

theorem low_raw (h : Law 0 f) (hn : 0 < n) (ha : 0 < a)
    (hp : ProfileOf f (BP.low 0 a)) (j : ℕ) :
    Integrable (fun x => information f x ^ j) (sampling f) ∧
    (∫ x, information f x ^ j ∂sampling f) = HD.G (n-1+j) a / HD.G (n-1) a := by
  have he := low_distribution h hn ha hp
  rw [(gamma_low _ ha).2] at he
  have ht := kernel_moment j (n-1) (A:=Ioc 0 a) measurableSet_Ioc Ioc_subset_Ioi_self (G_pos (n-1) ha)
  have hh : Measurable (fun t : ℝ => t^j) := measurable_id.pow_const _
  rw [← he,integrable_map_measure hh.aestronglyMeasurable (info_meas h).aemeasurable,
    integral_map (info_meas h).aemeasurable hh.aestronglyMeasurable] at ht
  exact ht

theorem high_raw (h : Law 0 f) (hc : 0 < c) (hp : ProfileOf f (BP.high 0 c)) (j : ℕ) :
    Integrable (fun z => (Z (information f) z+c)^j) ((sampling f).prod noise) ∧
    (∫ z, (Z (information f) z+c)^j ∂(sampling f).prod noise) = H (n+j) c / H n c := by
  have he := high_distribution h hc hp
  rw [(gamma_high _ hc).2] at he
  have ht := kernel_moment j n measurableSet_Ioi (Ioi_subset_Ioi hc.le) (H_pos n hc)
  have hh : Measurable (fun t : ℝ => t^j) := measurable_id.pow_const _
  have hm : Measurable (fun z => Z (information f) z + c) :=
    (((info_meas h).comp measurable_fst).add measurable_snd).add_const _
  rw [← he,integrable_map_measure hh.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hh.aestronglyMeasurable] at ht
  exact ht

theorem low_moments (h : Law 0 f) (hn : 0 < n) (ha : 0 < a)
    (hp : ProfileOf f (BP.low 0 a)) :
    mean f = n-deficit n a ∧
    (∫ x, information f x ^ 2 ∂sampling f) = ((n:ℝ)+1)*mean f - a*deficit n a := by
  have hm := (BL.moments h hn (by simp) hp).1
  rw [hm,(low_raw h hn ha hp 2).2,show n-1+2 = n+1 by omega,low_second hn ha]
  exact ⟨by linarith only [(low_formula hn ha).1],rfl⟩

theorem high_moments (h : Law 0 f) (hc : 0 < c) (hp : ProfileOf f (BP.high 0 c)) :
    (∫ z, Z (information f) z+c ∂(sampling f).prod noise) = (n:ℝ)+1 + r n c ∧
    (∫ z, (Z (information f) z+c)^2 ∂(sampling f).prod noise) =
      ((n:ℝ)+2) * (∫ z, Z (information f) z+c ∂(sampling f).prod noise) + c*r n c := by
  have hh := (high_raw h hc hp 1).2
  simp only [pow_one] at hh
  rw [hh,(high_raw h hc hp 2).2]
  exact ⟨high_first n hc,high_second n hc⟩

end Planar.HR
