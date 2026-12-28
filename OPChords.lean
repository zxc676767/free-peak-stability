import OPTrial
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

def chords (A B C : Set (Space n)) (z w : Space n) :=
  ∫ ω : Dir n, loss (blend A C z w) (blend B C z (-w)) (NJ.center C z) ω.1 ∂σ n

theorem mid_comm (A B : Set (Space n)) : mid A B=mid B A := by
  rw [mid,mid,mix,mix,show (1:ℝ)-1/2=1/2 by norm_num,add_comm]

theorem factored_from_chords [Nontrivial (Space n)]
    (ha : ∀ j, PR.Solid (A j)) (hc : ∀ j, PR.Solid (C j))
    (hK : PR.Solid K) (hK' : K ⊆ closedBall 0 R)
    (hz : z∈interior K) (hr : 0<r) (hR : 0<R) (hD : 0≤D)
    (hδ : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hd : Tendsto (fun j => hausdorffDist K (C j)) atTop (𝓝 0))
    (hp : ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖))
    (he : ∀ᶠ j in atTop, chords (A j) (B j) (C j) z (w j) ≤ D*(δ j)^2)
    (hv : Tendsto (fun j => ∫ ω, supportError (A j) (C j) K (w j) z (δ j) W ω ∂σ n)
      atTop (𝓝 0)) :
    Factored K z W := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and he)
  let p := fun j => j+N
  have hp' : Tendsto p atTop atTop := tendsto_add_atTop_nat N
  have hg (j) := (hN (p j) (Nat.le_add_left N j)).1
  have hb : 0<R+‖z‖ := by positivity
  apply centered_factor hK hz
  refine factorization (A:=fun j => blend (A (p j)) (C (p j)) z (w (p j)))
    (B:=fun j => blend (B (p j)) (C (p j)) z (-(w (p j))))
    (C:=fun j => NJ.center (C (p j)) z) (δ:=fun j => δ (p j)/2)
    (center_body hK z) (center_zero hz) hr (show 0<2*(R+‖z‖) by positivity)
    (show 0≤4*D by positivity) ((centered_out hK' z).trans
      (closedBall_subset_closedBall (by linarith only [hb])))
    (fun j => half_pos (hδ _)) ?_ (fun j => (hg j).pair)
    (fun j => (hg j).inC) ?_ ?_ ?_ ?_ ?_
  · simpa only [zero_div] using (ht.comp hp').div_const 2
  · intro j
    exact half_out (hg j).pair.mid (hg j).outC (interior_subset (hg j).pair.b0)
  · intro j
    exact half_out ((hg j).pair.mid.trans (mid_comm _ _)) (hg j).outC
      (interior_subset (hg j).pair.a0)
  · refine (hd.comp hp').congr' (Eventually.of_forall fun j => ?_)
    change hausdorffDist K (C (p j)) =
      hausdorffDist (NJ.center K z) (NJ.center (C (p j)) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  · intro j
    exact (hN (p j) (Nat.le_add_left N j)).2.trans_eq (by ring)
  · refine (hv.comp hp').congr' (Eventually.of_forall fun j => ?_)
    exact (blend_error (ha _) (hc _) hK hz (hg j).inside (hg j) (hδ _) W).symm

end Planar.OP
