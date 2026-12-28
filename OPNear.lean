import OPReflect
import OPCover
import OPAligned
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



theorem center_near (hd : OQ.Near K A) (z : Space n) :
    OQ.Near (NJ.center K z) (fun j => NJ.center (A j) z) := by
  refine Tendsto.congr' ?_ hd
  filter_upwards with j
  rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]

theorem aligned_near
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hm : ∀ j, C j=mid (A j) (B j)) :
    OQ.Near K (fun j => NJ.center (A j) (w j)) ∧
    OQ.Near K (fun j => NJ.center (B j) (-w j)) := by
  have aux (U : ℕ → Set (Space n))
      (hu : ∀ t>0, ∀ᶠ j in atTop, hausdorffDist (C j) (U j) ≤ 2*t) :
      OQ.Near K U := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu (ε/4) (by positivity),hF.hd.eventually_lt_const (half_pos hε)] with j hj hj'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
    have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded hF.body.nonempty (hF.solid j).nonempty
      hF.body.compact.isBounded (hF.solid j).compact.isBounded
    exact (hausdorffDist_triangle hf).trans_lt (by linarith only [hj,hj'])
  constructor
  · refine aux _ fun t ht => ?_
    filter_upwards [available h hg hδ hd he hF ht] with j hj
    exact (reflect (h j) (hg j) (hm j) ht hj).1
  refine aux _ fun t ht => ?_
  filter_upwards [available h hg hδ hd he hF ht] with j hj
  exact (reflect (h j) (hg j) (hm j) ht hj).2

theorem pair_capture (hk : PR.Solid K) (hz : 0∈interior K)
    (ha : ∀ j, PR.Solid (A j)) (hb : ∀ j, PR.Solid (B j)) (hc : ∀ j, PR.Solid (C j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hA : OQ.Near K A) (hB : OQ.Near K B) (hC : OQ.Near K C) :
    ∃ r>0, ∀ᶠ j in atTop, Pair (A j) (B j) (C j) ∧ closedBall 0 r ⊆ A j ∧
      closedBall 0 r ⊆ B j ∧ closedBall 0 r ⊆ C j := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  have hu (U : ℕ → Set (Space n)) (hu : ∀ j, PR.Solid (U j)) (hU : OQ.Near K U) :=
    interior_capture hk.compact hk.nonempty hu hU (isCompact_closedBall _ _) hs
  have hi (U : Set (Space n)) (hs : closedBall 0 r ⊆ U) : 0∈interior U :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds _ hr) hs)
  refine ⟨r,hr,?_⟩
  filter_upwards [hu _ ha hA,hu _ hb hB,hu _ hc hC] with j hj hj' hj''
  exact ⟨⟨ha j,hb j,hc j,hi _ hj,hi _ hj',hi _ hj'',hm j⟩,hj,hj',hj''⟩

end Planar.OP
