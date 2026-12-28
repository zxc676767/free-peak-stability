import JWLaw
import FGAsymptotic

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW
open Dimension ND Ref BP BL PR Warp
variable {u v w x y z t c p : ℝ}
variable {s : ℝ}

theorem levels (hs : 0 < 1+3*s) (hc : 0 ≤ c) :
    Law s (lawFn s c) ∧ ∀ y > 0, volume.real (level (lawFn s c) y) =
      Warp.V * FG.poly 1 lin quad (fun _ => endCoef) c (T s y) := by
  obtain ⟨h,_,h'⟩ := normalized hs hc
  refine ⟨h,fun y hy => ?_⟩
  rw [h' y hy]
  exact poly_volume hc (T_pos s hy).le

theorem variance_limit (hs : 0 < 1+3*s) :
    Tendsto (fun c => V.errorV s (lawFn s c)/c^2) (𝓝[>] 0) (𝓝 energy) := by
  rw [← constants.2.2.2.2]
  apply FG.expansion (m:=1) (by norm_num;exact hs) lin quad Warp.V (fun _ => endCoef)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact levels hs (show 0 < c from hc).le

theorem variance_remainder (hs : 0 < 1+3*s) :
    (fun c => V.errorV s (lawFn s c)-energy*c^2)
      =O[𝓝[>] (0:ℝ)] (fun c => c^3) := by
  rw [← constants.2.2.2.2]
  exact (FG.asymptotic (m:=1) (s:=s) (by norm_num;exact hs)
    lin quad Warp.V (fun _ => endCoef) (lawFn s) (by
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact levels hs (show 0 < c from hc).le)).2

theorem positive_deficit (hs : 0 < 1+3*s) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < V.errorV s (lawFn s c) := by
  filter_upwards [(variance_limit hs).eventually (lt_mem_nhds strict_gain.1),
    self_mem_nhdsWithin] with c hd hc
  exact lt_of_not_ge fun he => not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg he (sq_nonneg c)) hd

theorem ratio (hs : 0 < 1+3*s) :
    Tendsto (fun c => (numerator*c)/Real.sqrt (V.errorV s (lawFn s c)))
      (𝓝[>] 0) (𝓝 (numerator/Real.sqrt energy)) := by
  refine (tendsto_const_nhds.div (variance_limit hs).sqrt
    (Real.sqrt_pos.2 strict_gain.1).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin,positive_deficit hs] with c hc hd
  have h0 : 0 < c := hc
  dsimp
  rw [Real.sqrt_div hd.le,Real.sqrt_sq h0.le,div_div_eq_mul_div]
end Planar.JW
