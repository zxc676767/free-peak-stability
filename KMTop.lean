import KMFiber
import KXLow
import KQTranslation
import KPRegion

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

variable {l : Fin 3}

theorem top_average (hF : IsCompact F) (hg : 0 < γ) (M : Bounded B η z)
    (hi : Integrable (H γ η z F)) (hp : Regular β)
    (hd : 0 < δ) (hd' : δ ≤ 1) (α : ℝ) :
    (β*rate (true,l) η z - penalty B (scale B δ) δ γ) * volume.real (region (true,l) α δ)
      ≤ 2*δ * ∫ x in zone (true,l), H γ η z F x := by
  let i : Face := (true,l)
  let J := β*rate i η z - penalty B (scale B δ) δ γ
  have he : ∀ y ∈ region i α δ, J ≤ ∫ h in Icc (-δ) δ, H γ η z F (chart i y h) := by
    intro y hy
    have S := strip_at hd hd' hy
    have h := one_bound hF hg S.continuous η z hd.le 1
    simp only [integralLoss,one_smul] at h
    exact (sub_le_iff_le_add.mpr (upper S M hg hF hp)).trans h
  obtain ⟨hu,hv⟩ := translation_average hi (fun x => (H_bounds hF hg η z x).1)
    hd (slack_cont i) (slack_add i) (region_meas i α δ) (zone_meas i)
    (fun _ hx => start hx) (fun _ hx _ hh => top_zone hd hx hh)
  have hj : IntegrableOn (fun _ : E => J) (region i α δ) :=
    integrableOn_const.mpr (Or.inr (region_finite i α δ).lt_top)
  have hb := (setIntegral_mono_on hj hu (region_meas i α δ) he).trans hv
  rw [setIntegral_const,smul_eq_mul,mul_comm _ J] at hb
  exact hb

theorem zones {G : E → ℝ} (hi : Integrable G) (hn : ∀ x, 0 ≤ G x) :
    ∑ i : Face, (∫ x in zone i, G x) ≤ ∫ x, G x := by
  have he := integral_finset_sum (μ:=volume) Finset.univ
    (f:=fun i => (zone i).indicator G) (fun i _ => hi.indicator (zone_meas i))
  simp_rw [integral_indicator (zone_meas _)] at he
  rw [← he]
  apply integral_mono (integrable_finset_sum _ fun i _ => hi.indicator (zone_meas i)) hi
  intro x
  change (∑ i, (zone i).indicator G x) ≤ G x
  by_cases h : ∃ i, x ∈ zone i
  · obtain ⟨i,hx⟩ := h
    rw [Finset.sum_eq_single i,indicator_of_mem hx]
    · intro j _ hj
      exact indicator_of_not_mem (Set.disjoint_left.mp (zone_disjoint (Ne.symm hj)) hx) _
    simp
  push_neg at h
  simpa [h] using hn x
end Planar.JW.Patch
