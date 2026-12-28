import KDIntegrated
import KANumbers

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
open KA

theorem Control.oscillation {δ : ℝ} (h : Control H D W t)
    (hh : Integrable H μ) (hd : Integrable D μ) (hw : Integrable W μ)
    (hn : ∀ x ∈ I, 0 ≤ W x) (hδ : 0 < δ) (hs : δ ≤ 1/16)
    (ht : 1/6 ≤ (1-t)*t) (hv : (∫ x, W x ∂μ) ≤ 5)
    (hm : (∫ x, D x ∂μ) ≤ 4*δ) :
    dev H ≤ 1200*Real.sqrt δ := by
  obtain ⟨m,he⟩ := select_mesh hδ hs
  have hl : 0 ≤ dev H := integral_nonneg fun _ => abs_nonneg _
  have h0 := (mul_le_mul_of_nonneg_right ht hl).trans (h.integrated hh hd hw hn m)
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 8/((m:ℝ)+2) by positivity))
    (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4*((m:ℝ)+2) by positivity))
  linarith only [h0,h1,he]

theorem translate_dev (hh : Integrable H μ) (z : ℝ) :
    (∫ x, |H x-z| ∂μ) ≤ dev H + |(∫ x, H x ∂μ)-z| := by
  let L := ∫ x, H x ∂μ
  have h2 : Integrable (fun x => |H x-L|) μ := dev_integrable hh
  have h1 : Integrable (fun x => |H x-z|) μ := (hh.sub (integrable_const z)).abs
  have h3 : Integrable (fun _ : ℝ => |L-z|) μ := integrable_const _
  refine (integral_mono h1 (h2.add h3) (fun x => abs_sub_le (H x) L z)).trans_eq ?_
  rw [integral_add' h2 h3,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rfl
end Planar.KD
