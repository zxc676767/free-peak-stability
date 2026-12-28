import OPActual
import OPActualTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}
open NJ
local notation "Ipos" => Ioi (0:ℝ)
variable {ω : Dir n}

open JS LV
variable {w : Space n}

variable {X : Space n → Space n} {G : Set (Space n)} {M : ℝ}


variable {A B C : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n}
  {δ : ℕ → ℝ} {w : ℕ → Space n} {V : Velocity n} {W : Edge n}
  {P : ℕ → ℝ≥0} {D' : ℝ}
variable {G : ℕ → Set (Space n)}



theorem align_trace [Nontrivial (Space n)] (hn : 0<n)
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, ∃ G, Tight (B j) (C j) G (Y j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hb : ∀ j, PR.Solid (B j)) (hv : ∀ j, volume.real (B j)=1)
    (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hD : 0<D) (hk : volume.real K=1) (hz : z∈interior K)
    (hw : Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0)) :
    Aligned (NJ.center K z) (fun j => move (B j) (-w j) z)
      (fun j => move (A j) (w j) z) (fun j => NJ.center (C j) z) δ (component K z W) := by
  obtain ⟨r,hr,hp⟩ := ball_eventually hn h hg hm hb hv hc hδ hd he hF hz
  choose G hG using hg
  obtain ⟨h₁,h₂⟩ := aligned_near h hG hδ hd he hF hm
  have hA := center_near h₂ z
  have hB := center_near h₁ z
  have hC := center_near hF.hd z
  have hK := center_body hF.body z
  have hZ := center_zero hz
  have ha (j) := move_solid (hb j) (-w j) z
  have hb' (j) := move_solid (h j).a (w j) z
  have hc' (j) := center_body (h j).c z
  have hm' (j) := move_mid (hm j) z (w j)
  obtain ⟨u,hu,hu'⟩ := pair_capture hK hZ ha hb' hc' hm' hA hB hC
  obtain ⟨hi,ht⟩ := actual_trace h hG hδ hd he hF hm hr hR hc hp hb hz hw
  have hq := actual_chords hn h hG hm hb hv hr hR hc hδ he hp hu hu' hw
  refine ⟨hK,hZ,by rw [center_vol,hk],ha,hb',fun j => move_unit (hv j) _ _,
    fun j => move_unit (h j).unit _ _,hδ,hd,hm',hA,hB,hC,hu'.mono fun _ hj => hj.1,
    ⟨D,hD,?_⟩,hq,hi,ht⟩
  intro j
  rw [center_vol]
  exact he j

end Planar.OP
