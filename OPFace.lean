import OPResult
import HGNearest
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OP
open Dimension NP
variable {n : ℕ} {A B C K : Set (Space n)} {x y z : Space n}
  {L δ D : ℝ} {p q : Dual n}
variable {S F H : Set (Space n)} {P : Space n → Dual n} {Y : Space n → Space n}
  {r R t : ℝ} {b u v d : Space n}


/-- The entire support face, including its relative boundary. -/
def face (K : Set (Space n)) (p : Dual n) := K ∩ {x | p x=supVal K p}

theorem face_compact (hk : PR.Solid K) (p : Dual n) : IsCompact (face K p) :=
  hk.compact.inter_right (isClosed_eq p.continuous continuous_const)

theorem face_convex (hk : PR.Solid K) (p : Dual n) : Convex ℝ (face K p) := by
  intro u hu v hv a b ha hb he
  refine ⟨hk.convex hu.1 hv.1 ha hb he,?_⟩
  change p (a • u + b • v) = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    show p u = supVal K p from hu.2,show p v = supVal K p from hv.2,
    ← add_mul,he,one_mul]

theorem face_nonempty (hk : PR.Solid K) (p : Dual n) : (face K p).Nonempty := by
  obtain ⟨x,hx,he,_⟩ := sup_bound hk p
  exact ⟨x,hx,he.symm⟩

def foot (hk : PR.Solid K) (p : Dual n) : Space n → Space n :=
  (HG.foot_exists (face_nonempty hk p) (face_compact hk p) (face_convex hk p)).choose

theorem foot_spec (hk : PR.Solid K) (p : Dual n) :
    HG.foot (foot hk p) (face K p) :=
  (HG.foot_exists (face_nonempty hk p) (face_compact hk p) (face_convex hk p)).choose_spec

theorem same_foot (hp : HG.foot Y F) (hy : y∈F)
    (hh : ∀ w∈F, ⟪b-y,w-y⟫ ≤ 0) : y=Y b := by
  have h₁ := (hp b).2 y hy
  have h₂ := hh _ (hp b).1
  have h₃ : ⟪y-Y b,y-Y b⟫ ≤ 0 := by
    rw [← neg_sub y (Y b),inner_neg_right] at h₂
    rw [show y-Y b = (b-Y b)-(b-y) by abel,inner_sub_left]
    rw [show b-Y b-(b-y)=y-Y b by abel]
    linarith only [h₁,h₂]
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp h₃)

theorem foot_pyth (hp : HG.foot Y F) (hy : y∈F) (b : Space n) :
    ‖b-Y b‖^2 + ‖y-Y b‖^2 ≤ ‖b-y‖^2 := by
  have h := (hp b).2 y hy
  rw [show b-y = b-Y b-(y-Y b) by abel,norm_sub_sq_real (b-Y b) (y-Y b)]
  linarith only [h]

theorem shift_foot (hp : HG.foot Y F) (hl : Y b-d ∈ F) (hr : Y b+d ∈ F) :
    Y (b+d) = Y b+d := by
  symm
  apply same_foot hp hr
  intro w hw
  have hh := (hp b).2 _ hl
  rw [show Y b-d-Y b= -d by abel,inner_neg_right] at hh
  rw [add_sub_add_right_eq_sub,← sub_sub,inner_sub_right]
  linarith only [(hp b).2 w hw,hh]

end Planar.OP
