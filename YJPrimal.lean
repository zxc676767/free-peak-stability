import YJAngle
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YJ
open Ref YH
variable {n : ℕ} {s c d P Q r h : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

theorem constrained (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ)
    (hH : Integrable H μ) (hm : (∫ ω, H ω ∂μ)=0) :
    score n s (plus μ R) (minus μ R) ≤ loss n s μ R H := by
  obtain ⟨c,hc,hb⟩ := balance_exists hn hs (plus_nn μ R) (minus_nn μ R)
  rw [score_eq hn hs (plus_nn _ _) (minus_nn _ _) hc hb]
  exact (dual hn hs hc hR hH hm).1

theorem optimal_iff (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ)
    (hH : Integrable H μ) (hm : (∫ ω, H ω ∂μ)=0)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c (plus μ R) (minus μ R)) :
    loss n s μ R H = score n s (plus μ R) (minus μ R) ↔
      ∀ᵐ ω ∂μ, H ω = profile n s c (R ω) := by
  rw [score_eq hn hs (plus_nn _ _) (minus_nn _ _) hc hb]
  exact (dual hn hs hc hR hH hm).2

theorem realize (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R μ)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c (plus μ R) (minus μ R)) :
    Integrable (fun ω => profile n s c (R ω)) μ ∧
    (∫ ω, profile n s c (R ω) ∂μ)=0 ∧
    loss n s μ R (fun ω => profile n s c (R ω)) = score n s (plus μ R) (minus μ R) := by
  have hi := profile_int hR n s c
  have hm := (centered_iff hR).mpr hb
  exact ⟨hi,hm,(optimal_iff hn hs hR hi hm hc hb).mpr (Eventually.of_forall fun _ => rfl)⟩
end Planar.YJ
