import OPCapture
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


theorem interior_points
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, Tight (B j) (C j) (G j) (Y j))
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hz : z∈interior K) (ht : 0<t) :
    ∀ᶠ j in atTop, ∃ y∈G j, dist z y≤t ∧ ‖disp (X j) (w j) y‖ ≤ t := by
  obtain ⟨a,ha,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  let r := min t a
  have hr : 0<r := lt_min ht ha
  have hrz := (closedBall_subset_closedBall (x:=z) (min_le_right t a)).trans hb'
  let T := fun j => scaled (X j) (w j) (δ j)
  let μ := volume.restrict (closedBall z r)
  have hi : ∀ᶠ j in atTop, MemLp (T j) 2 μ := by
    apply Eventually.of_forall
    intro j
    have hc : Continuous (T j) := ((h j).scaled_lip (w j) (δ j)).continuous
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  obtain ⟨M,hM,hT⟩ := square_bd (F:=T) (V:=V) (μ:=μ)
    (hF.local_limit (isCompact_closedBall _ _) ⟨z,mem_closedBall_self hr.le⟩
      hrz) hi ((Lp.memLp V).restrict _)
  have hp : 0 < volume.real (closedBall z r)*r^2 := by
    rw [mass_eq]
    exact mul_pos (NJ.mass_pos n hr) (sq_pos_of_pos hr)
  have ht := (hd.pow 2).const_mul (M+r^2*D)
  rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at ht
  filter_upwards [hF.capture (isCompact_closedBall _ _) hrz,hT,ht.eventually_lt_const hp]
    with j hj h₁ h₂
  obtain ⟨x,hx,hx',hx''⟩ := anchor_on (w:=w j) (isCompact_closedBall _ _) (h j) (hg j)
    hr hj (hδ j) (he j) h₁ h₂
  refine ⟨x,hx,?_,hx''.trans (min_le_left _ _)⟩
  rw [dist_comm]
  exact (mem_closedBall.mp hx').trans (min_le_left _ _)

end Planar.OP
