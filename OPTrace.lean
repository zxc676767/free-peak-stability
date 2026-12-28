import OPQuadratic
import OPBall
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

theorem factor_trace [Nontrivial (Space n)] (hn : 0<n)
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, ∃ G, Tight (B j) (C j) G (Y j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hb : ∀ j, PR.Solid (B j)) (hv : ∀ j, volume.real (B j)=1)
    (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hk : K ⊆ closedBall 0 R) (hz : z∈interior K)
    (hw : Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0))
    (ht : Tendsto (fun j => ∫ ω, supportError (A j) (C j) K (w j) z (δ j) W ω ∂σ n)
      atTop (𝓝 0)) :
    Factored K z W := by
  obtain ⟨r,hr,hp⟩ := ball_eventually hn h hg hm hb hv hc hδ hd he hF hz
  obtain ⟨T,hT,hg'⟩ := chord_estimate hn h hg hm hr hR hc hδ he hp hw
  exact factored_from_chords (fun j => (h j).a) (fun j => (h j).c) hF.body hk hz hr
    hR hT.le hδ hd hF.hd hp hg' ht

end Planar.OP
