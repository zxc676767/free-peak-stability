import BDWUpper
import BBDLimit
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open BAV BCQ
variable {F : ℝ → Space (n+1) → ℝ} {D : ℕ → ℝ} {y : ℝ}


theorem distance (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : p∈K) (hp : PR.Solid P)
    (hf : Facets (NJ.center K p) l h m) (hF : Realizes s K P p F) :
    Tendsto (fun d => FP.dist s (F d)/d) (𝓝[>] (0:ℝ))
      (𝓝 (value (BCL.bill s l h (fun i => supVal P (l i)) m)/(2*volume.real K))) := by
  refine BBD.limit (BCW.distance hn hs hk hz hp hf hF) ?_
  intro D hd hD
  have h₀ : 0∈NJ.center K p := by simpa [NJ.center] using hz
  have ht := upper hn hs (OP.center_body hk p) h₀ hf hp
    (g:=fun i => supVal P (l i)) (fun _ => rfl) (centered hk hF) hd hD
  rwa [OP.center_vol] at ht

end Planar.BDW
