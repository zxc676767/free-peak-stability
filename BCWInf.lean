import BBXMinima
import BCWFull
import BCPResult
import BCGResult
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


variable {f : ℝ → Space (n+1) → ℝ}

theorem envelope (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (h₀ : 0∈K) (hp : PR.Solid P) (hF : Facets K v h m)
    (hf : Realizes s K P 0 f)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H₀ j) ∧ BL.mean (H₀ j)=Center.mu (n+1) s)
    (hC : ∀ᶠ j in atTop, BL.tv (f (D j)) (H₀ j) ≤ C*D j) :
    2*C*volume.real K ∈ BBX.levels (n+1) (BCL.bill s v h (fun i => supVal P (v i)) m) := by
  have he : NJ.center K 0=K := by ext; simp [NJ.center]
  obtain ⟨β,x,hfit⟩ := BCP.compact (G:=f ∘ D) hn hs hk h₀ hp hd hD
    (Eventually.of_forall fun j => ⟨(hf _ (hd j)).1,fun y hy => by
      simpa only [Function.comp_apply,he] using (hf _ (hd j)).2.1 y hy.le⟩) hH hC
  exact ⟨β,x,fun _ hc => full hn hs hc hk h₀ hp hF hfit⟩

theorem infimum (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (h₀ : 0∈K) (hp : PR.Solid P) (hF : Facets K v h m)
    (hf : Realizes s K P 0 f)
    (ha : ∀ u ∈ BBX.levels (n+1) (BCL.bill s v h (fun i => supVal P (v i)) m), a≤u) :
    ∀ c : ℝ, c<a/(2*volume.real K) → ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f d) := by
  refine BBZ.distance (by omega) hs ?_
  intro D hd hD H C hH hC
  have ht := ha _ (envelope hn hs hk h₀ hp hF hf hd hD hH hC)
  rw [div_le_iff₀ (mul_pos two_pos hk.pos)]
  exact ht.trans_eq (by ring)

theorem global_bound {j : ℕ} {X Y : Set (Space (j+2))} {l : ι → Dual (j+2)}
    (hs : 0<1+((j+2:ℕ):ℝ)*s) (hk : PR.Solid X) (h₀ : 0∈X) (hp : PR.Solid Y)
    (hF : Facets X l h m) (he : 0<OQ.Q X X Y)
    (ha : ∀ u ∈ BBX.levels (j+2) (BCL.bill s l h (fun i => supVal Y (l i)) m), a≤u) :
    a/(2*volume.real X)/Real.sqrt (OQ.Q X X Y) ≤ IGH.lower j s :=
  BCG.recover hs hk h₀ hp he (fun _ hf => infimum (by omega) hs hk h₀ hp hF hf ha)

end Planar.BCW
