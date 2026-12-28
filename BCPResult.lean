import BBWFit
import BCPExtract
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCP
open Dimension ND Ref HG
variable {n : ℕ} {s C : ℝ} {K P : Set (Space (n+1))}
  {D : ℕ → ℝ} {G H : ℕ → Space (n+1) → ℝ}

/-- Compactness of the free-peak fit for a perturbing solid P in arbitrary
position. The reference body K still carries the marked origin. -/
theorem compact (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j) ∧ BL.mean (H j)=Center.mu (n+1) s)
    (hC : ∀ᶠ j in atTop, BL.tv (G j) (H j) ≤ C*D j) :
    ∃ β x, BBW.Fit s C K P β x := by
  have hm := BBZ.peak hn hs hk hp hd hD hG
  obtain ⟨i,W,b,Z,β,x,hi,hb,hZ,hw,hfit⟩ := BCP.extract (by omega) hs hk hz hp
    hd hD hG hH (inv_pos.mpr (mul_pos hk.pos (FG.J_pos hs))) hm hC
  have ht := hi.tendsto_atTop
  exact ⟨β,x,D ∘ i,b,Z,W,G ∘ i,H ∘ i,fun j => hd _,hD.comp ht,hb,hZ,hw,ht.eventually hG,
    ht.eventually (hH.mono fun _ hj => hj.1),hfit,
    fun _ hB => ht.eventually (BBZ.cap hn hs hk hp hd hD hG hC hB)⟩

end Planar.BCP
