import OPBlend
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

theorem blend_in (hc : closedBall z (4*r) ⊆ C)
    (hx : x∈A) (hd : ‖x-(z+w)‖ ≤ 2*r) :
    closedBall 0 r ⊆ blend A C z w := by
  let a := x-(z+w)
  have ha : a ∈ NJ.center A (z+w) := by
    change z+w+(x-(z+w))∈A
    simpa using hx
  intro y hy
  let b := (2:ℝ) • y-a
  have hb : b∈NJ.center C z := by
    change z+b ∈ C
    apply hc
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy)
      (by norm_num : (0:ℝ)≤2)) hd).trans_eq (by ring)
  exact mem_mid.mpr ⟨a,ha,b,hb,by unfold half b;module⟩

theorem half_out (hm : C=mid A B) (hc : C ⊆ closedBall 0 R) (hb : 0∈B) :
    A ⊆ closedBall 0 (2*R) := by
  intro x hx
  rw [hm] at hc
  have hh := mem_closedBall_zero_iff.mp (hc (mid_mem hx hb))
  rw [half,smul_zero,add_zero,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at hh
  exact mem_closedBall_zero_iff.mpr (by linarith only [hh])

theorem ball_int (hr : 0<r) (hb : closedBall 0 r ⊆ K) : 0∈interior K :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds 0 hr) hb)

structure Padded (A B C : Set (Space n)) (z w : Space n) (r R : ℝ) : Prop where
  pair : Pair (blend A C z w) (blend B C z (-w)) (NJ.center C z)
  unitA : 1≤volume.real (blend A C z w)
  unitB : 1≤volume.real (blend B C z (-w))
  inA : closedBall 0 r ⊆ blend A C z w
  inB : closedBall 0 r ⊆ blend B C z (-w)
  inC : closedBall 0 r ⊆ NJ.center C z
  outC : NJ.center C z ⊆ closedBall 0 R

theorem padded (hn : 0<n) (h : Transport A C X Y) (ht : Tight B C G Y)
    (hm : C=mid A B) (hb : PR.Solid B) (hv : volume.real B=1)
    (hr : 0<r) (hc : closedBall z (4*r) ⊆ C) (hR : NJ.center C z ⊆ closedBall 0 R)
    (hx : x∈G) (hx' : x∈closedBall z r) (hd : ‖disp X w x‖ ≤ r) :
    Padded A B C z w r R := by
  have hh : 1≤volume.real C := by
    rw [hm]
    exact mix_lb hn h.a hb h.unit hv (by norm_num)
  have hx₀ : ‖x-z‖ ≤ r := by rwa [mem_closedBall,dist_eq_norm] at hx'
  have ha₁ : ‖X x-(z+w)‖ ≤ 2*r := by
    rw [show X x-(z+w)=disp X w x + (x-z) by unfold disp;abel]
    exact (norm_add_le _ _).trans ((add_le_add hd hx₀).trans_eq (by ring))
  have hb₁ : ‖Y x-(z+-w)‖ ≤ 2*r := by
    have he := h.sum x
    rw [two_smul] at he
    rw [show Y x-(z+-w)=(x-z)-disp X w x by unfold disp;rw [← sub_eq_iff_eq_add'.mpr he.symm];abel]
    exact (norm_sub_le _ _).trans ((add_le_add hx₀ hd).trans_eq (by ring))
  have ha₂ := blend_in hc (h.mem x) ha₁
  have hb₂ := blend_in hc (ht.mem _ hx) hb₁
  have hc₂ : closedBall 0 r ⊆ NJ.center C z := by
    intro y hy
    change z+y∈C
    apply hc
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hy).trans (by linarith only [hr])
  exact ⟨⟨blend_body hn h.a h.c h.unit hh _ _,blend_body hn hb h.c hv hh _ _,
    center_body h.c z,ball_int hr ha₂,ball_int hr hb₂,ball_int hr hc₂,
    blend_mid h.c hm _ _⟩,blend_vol hn h.a h.c h.unit hh _ _,blend_vol hn hb h.c hv hh _ _,
    ha₂,hb₂,hc₂,hR⟩

end Planar.OP
