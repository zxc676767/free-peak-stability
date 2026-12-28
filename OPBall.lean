import OPNudge
import OPAnchor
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

theorem ball_eventually (hn : 0<n)
    (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hg : ∀ j, ∃ G, Tight (B j) (C j) G (Y j))
    (hm : ∀ j, C j=mid (A j) (B j))
    (hb : ∀ j, PR.Solid (B j)) (hv : ∀ j, volume.real (B j)=1)
    (hR : ∀ j, C j ⊆ closedBall 0 R)
    (hδ : ∀ j, 0<δ j) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j, volume.real (C j)-1 ≤ D*(δ j)^2)
    (hF : Family K C (fun j => scaled (X j) (w j) (δ j)) V P D')
    (hz : z∈interior K) :
    ∃ r>0, ∀ᶠ j in atTop, Padded (A j) (B j) (C j) z (w j) r (R+‖z‖) := by
  obtain ⟨a,ha,hb'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  let r := a/4
  have hr : 0<r := by unfold r;positivity
  have hu := closedBall_subset_closedBall (x:=z) (show r≤a by unfold r;linarith)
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
      (hu.trans hb')) hi ((Lp.memLp V).restrict _)
  have hp : 0 < volume.real (closedBall z r)*r^2 := by
    rw [mass_eq]
    exact mul_pos (NJ.mass_pos n hr) (sq_pos_of_pos hr)
  have ht := (hd.pow 2).const_mul (M+r^2*D)
  rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at ht
  refine ⟨r,hr,?_⟩
  filter_upwards [hF.capture (isCompact_closedBall _ _) hb',hT,ht.eventually_lt_const hp]
    with j hj h₁ h₂
  obtain ⟨G,hg'⟩ := hg j
  obtain ⟨x,hx,hx',hx''⟩ := anchor (w:=w j) (h j) hg' hr (hu.trans hj)
    (hδ j) (he j) h₁ h₂
  have hc : closedBall z (4*r) ⊆ C j := by rw [show 4*r=a by unfold r;ring];exact hj
  exact padded hn (h j) hg' (hm j) (hb j) (hv j) hr hc (centered_out (hR j) z) hx hx' hx''

end Planar.OP
