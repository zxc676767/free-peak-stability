import PDBest
import PAResult
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PD
open Dimension NP NJ KY LD LY JS LU JGTV ND Ref LK LP NA OD
variable {s u v y c C r : ℝ} {f g : Space 2 → ℝ} {e : planeMap}
  {F G : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {P : ℕ → Space 2} {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ}
  {L : ℝ → ℝ} {j : ℕ}

theorem fitted (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hl : OC.Limit s u v F m o b₀ X₀ U)
    (hk : PR.Solid X₀) (hz : z∈interior X₀)
    {x : Space 2} (hx : Tendsto (foot s u v F o b₀ z) atTop (𝓝 x))
    (hm : FlatMid s u v F m o) :
    Trials hk hz s u v F U x := by
  intro V₁ ha r ξ
  have hc : ∀ j, PR.Solid (middle F m o u v j) :=
    fun j => solid_mid (hl.2.2.1 j) (hl.2.2.2.1 j)
  obtain ⟨_,P,D,l,d,_,_,hg,hw,C,_,hb⟩ :=
    PA.fitted hs h hl hk hz hc ha.sweep hx hm ha.2.2 r ξ
  exact trial hs h hl.1 hl.2.2.2.2.1 hg hw hb

theorem extract (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (hf : Tendsto F atTop (near 2 s)) :
    ∃ (k : ℕ → ℕ) (m : ℕ → planeMap) (o w : ℕ → Space 2) (X₀ : Set (Space 2))
      (U : Dual 2 → ℝ), StrictMono k ∧ OC.Limit s u v (F ∘ k) m o w X₀ U ∧
      FlatMid s u v (F ∘ k) m o ∧
      ∃ (hk : PR.Solid X₀) (z : Space 2) (hz : z∈interior X₀),
        ∃ x∈(prof hk hz).body, Tendsto (foot s u v (F ∘ k) o w z) atTop (𝓝 x) ∧
          Trials hk hz s u v (F ∘ k) U x ∧ (scores hk hz s u v U x).Nonempty ∧
          0≤sInf (scores hk hz s u v U x) ∧ Upper s (F ∘ k) (sInf (scores hk hz s u v U x)) := by
  obtain ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht⟩ := flat_extract hs h hf
  have ha := fitted hs h hl hK hz ht hm
  exact ⟨k,m,o,w,X,U,hk,hl,hm,hK,z,hz,x,hx,ht,ha,ha.best hl⟩
end Planar.PD
