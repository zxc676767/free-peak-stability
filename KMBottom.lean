import KMRadial
import KXLow
import KQRadial
import KMSum

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

theorem undo_kernel {a K J v : ℝ} (ha : 0 < a) (hb : a < 1) (hd : 0 < δ)
    (h : J*v ≤ 2*δ*(2*((1-a)/a))*K) :
    a/(2*(1-a)) * (v/(2*δ))*J ≤ K := by
  have hc : 0<1-a := by linarith
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ a/(2*(1-a))/(2*δ) by positivity)
  convert he using 1
  · ring
  field_simp
  ring

theorem bottom_average (hF : PR.Solid F) (h₀ : 0 ∈ F) (hg : 0 < γ) (M : Bounded B η z)
    (hi : Integrable (H γ η z F)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ha : 0 < α-6*δ) (hb : α < 1) (l : Fin 3) :
    coef (false,l) α δ * (priceAt (false,l) * rate (false,l) η z - penalty B (scale B δ) δ γ)
      ≤ ∫ x in zone (false,l), H γ η z F x := by
  let i : Face := (false,l)
  have ht : α-6*δ < 1 := by linarith
  apply undo_kernel ha ht hd
  refine radial_average hi (fun x => (H_bounds hF.compact hg η z x).1)
    (H_meas hF.compact hg η z) (fun x => (H_bounds hF.compact hg η z x).2)
    hd (slack_cont i) (slack_add i) (region_meas i α δ) (region_finite i α δ)
    (zone_meas i) radius_meas ha ht (fun _ hx => start hx)
    (fun _ hx _ hh _ hr => low_zone hd hx hh hr) ?_
  intro y hy
  have S := strip_at hd hd' hy
  have h := loss_radial hF.compact hg S.continuous η z hd.le
  exact (sub_le_iff_le_add.mpr
    (lower S M hg hF.compact hF.convex h₀ (prices_ok l).2)).trans h
end Planar.JW.Patch
