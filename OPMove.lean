import OPNear
import OPNormalL2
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



abbrev move (A : Set (Space n)) (w z : Space n) := NJ.center (NJ.center A w) z

theorem move_solid (ha : PR.Solid A) (w z : Space n) : PR.Solid (move A w z) :=
  center_body (center_body ha w) z

theorem move_unit (ha : volume.real A=1) (w z : Space n) : volume.real (move A w z)=1 := by
  rw [move,center_vol,center_vol,ha]

theorem move_mid (hm : C=mid A B) (z w : Space n) :
    NJ.center C z=mid (move B (-w) z) (move A w z) := by
  rw [mid_comm,move,move,center_twice,center_twice]
  exact raw_mid hm z w

theorem move_ratio (ha : PR.Solid A) (hb : PR.Solid B) (hc : PR.Solid C) (hm : C=mid A B)
    (z w : Space n) (δ : ℝ) (p : Dual n) :
    (supVal (move A w z) p-supVal (move B (-w) z) p)/(2*δ) = change A C w δ p := by
  rw [move,move,center_twice,center_twice,center_sup ha,center_sup hb,map_add,map_add,map_neg]
  have hu := sup_midpoint ha hb hc hm p
  rw [show supVal A p-(p z+p w)-(supVal B p-(p z+-p w)) =
    2*(supVal A p-p w-supVal C p) by linarith only [hu],mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  rfl

theorem move_error [Nontrivial (Space n)] (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hm : C=mid A B) (hz : z∈interior C) (w : Space n) (δ : ℝ) (W : Edge n) :
    OQ.error 2 (NJ.center C z) (move B (-w) z) (move A w z) 0 (2*δ) (component K z W) =
      (∫ ω, (supportError A C K w z δ W ω)^2 ∂σ n) := by
  apply integral_congr_ae
  filter_upwards [centered_nu hc hz] with ω hω
  unfold OQ.loss
  rw [hω,move_ratio ha hb hc hm]
  rfl

theorem move_square (ha : PR.Solid A) (hb : PR.Solid B)
    (hc : PR.Solid C) (hm : C=mid A B) (hp : Padded A B C z w r R)
    (ht : Touch (NJ.center C z) x p) :
    (supVal (move B (-w) z) p-1)^2=4*(supVal (blend A C z w) p-1)^2 := by
  have hi := blend_support ha hc hp ht
  have hu := sup_midpoint ha hb hc hm p
  have he := ht.support
  rw [center_sup hc] at he
  rw [move,center_twice,center_sup hb,map_add,map_neg]
  rw [show supVal B p-(p z+-p w)-1= -2*(supVal (blend A C z w) p-1)
    by linarith only [hi,hu,he]]
  ring

end Planar.OP
