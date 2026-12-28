import OPStrong
import OPMove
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



theorem actual_trace [Nontrivial (Space n)]
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hm : ∀ j, C j=mid (A j) (B j))
    (hr : 0<r) (hR : 0<R) (hc : ∀ j, C j ⊆ closedBall 0 R)
    (hp : ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖))
    (hb : ∀ j, PR.Solid (B j)) (hz : z∈interior K)
    (hw : Tendsto (fun j => ∫ ω, ‖trace (scaled (X j) (w j) (δ j)) (C j) z ω-W ω‖^2 ∂σ n)
        atTop (𝓝 0)) :
    MemLp (component K z W) 2 (σ n) ∧
    Tendsto (fun j => OQ.error 2 (NJ.center (C j) z) (move (B j) (-w j) z)
      (move (A j) (w j) z) 0 (2*δ j) (component K z W)) atTop (𝓝 0) := by
  obtain ⟨h₀,M,hM,h₁,h₂,h₃⟩ := component_L2 hF.body hF.solid hF.hd hz W
  obtain ⟨hi,ht⟩ := residual_L2 h hg hδ hd he hF hm hr hR hc hp
  have hlim := ((ht.add (hw.const_mul (M^2))).add h₃).const_mul 3
  rw [mul_zero,add_zero,add_zero,mul_zero] at hlim
  refine ⟨h₀,squeeze_zero' ?_ ?_ hlim⟩
  · filter_upwards with j
    exact integral_nonneg (fun _ => sq_nonneg _)
  filter_upwards [hp,hi,h₁,h₂] with j hj hj' hu hv
  rw [move_error (h j).a (hb j) (h j).c (hm j) hj.inside]
  exact support_square (h j) W hj.inside hM hu hj' hv h₀

end Planar.OP
