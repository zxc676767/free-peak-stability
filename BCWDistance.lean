import BCWInf
import BCUResult
import BCQDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open YH BAT BAV
variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}

open BCQ
variable {f : ℝ → Space (n+1) → ℝ}

theorem centered (hk : PR.Solid K) (hf : Realizes s K P p f) :
    Realizes s (NJ.center K p) P 0 f := by
  intro d hd
  have he : NJ.center (NJ.center K p) 0=NJ.center K p := by ext; simp [NJ.center]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hf d hd
  rw [he]
  exact ⟨h₀,h₁,h₂,h₃,fun y hy l => by
    rw [OP.center_sup hk,map_zero,sub_zero,h₄ y hy l]⟩

theorem distance (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : p∈K) (hp : PR.Solid P)
    (hF : Facets (NJ.center K p) v h m) (hf : Realizes s K P p f) :
    ∀ c : ℝ, c<value (BCL.bill s v h (fun i => supVal P (v i)) m)/(2*volume.real K) →
      ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f d) := by
  have h₀ : 0∈NJ.center K p := by simpa [NJ.center] using hz
  have hl := infimum hn hs (OP.center_body hk p) h₀ hp hF (centered hk hf)
    (fun _ hu => (marked hn hs (weights hF) v h (fun i => supVal P (v i))).1.2 hu)
  rwa [OP.center_vol] at hl

theorem global {j : ℕ} {X Y : Set (Space (j+2))} {l : ι → Dual (j+2)} {u : Space (j+2)}
    (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : 0<OQ.Q X X Y) :
    value (BCL.bill s l h (fun i => supVal Y (l i)) m)/(2*volume.real X)/
      Real.sqrt (OQ.Q X X Y) ≤ IGH.lower j s :=
  BCG.recover_at hs hk hz hp he (fun _ hf => distance (by omega) hs hk hz hp hF hf)

theorem certificate {j : ℕ} {X Y : Set (Space (j+2))} {l : ι → Dual (j+2)}
    {u : Space (j+2)} {a : ι → ℝ}
    (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (hz : u∈X) (hp : PR.Solid Y)
    (hF : Facets (NJ.center X u) l h m) (he : 0<OQ.Q X X Y)
    (hc : c∈Ioo (-1:ℝ) 1) (ha : BCL.Certificate s l h m c a) :
    (∑ i,m i*a i*supVal Y (l i))/(2*volume.real X)/Real.sqrt (OQ.Q X X Y) ≤ IGH.lower j s :=
  (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (BCQ.lower (by omega) hs (weights hF) hc ha (fun i => supVal Y (l i)))
    (by positivity)) (Real.sqrt_nonneg _)).trans (global hs hk hz hp hF he)

end Planar.BCW
