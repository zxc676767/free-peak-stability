import VFDistance

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref

/-- All three flat family equivalents. The displacement d is inverted only locally. -/
theorem flat_limit {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (Tendsto (fun c => loss n s c/c) (𝓝[>] 0) (𝓝 1)) ∧
    (Tendsto (fun c => gap n s c / c^(n+1)) (𝓝[>] 0) (𝓝 (coeff n s))) ∧
    (Tendsto (fun c => dist n s c/c) (𝓝[>] 0) (𝓝 (peak n s))) := by
  refine ⟨?_,Flat.unslide (f:=gap n s) (s:=s) (Flat.gap_limit hs),?_⟩
  · have h := Flat.unslide (f:=loss n s) (s:=s) (k:=1)
      (by simpa only [pow_one] using Flat.loss_limit hn hs)
    simpa only [pow_one] using h
  have h := Flat.unslide (f:=dist n s) (s:=s) (k:=1)
    (by simpa only [pow_one] using Flat.distance_limit hn hs)
  simpa only [pow_one] using h

end Planar.V
