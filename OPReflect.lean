import OPTrace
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



theorem raw_mid (hm : C=mid A B) (z w : Space n) :
    NJ.center C z = mid (NJ.center A (z+w)) (NJ.center B (z+-w)) := by
    ext x
    rw [mem_mid]
    change z+x∈C ↔ _
    rw [hm,mem_mid]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      refine ⟨a-(z+w),?_,b-(z+-w),?_,?_⟩
      · change z+w+(a-(z+w))∈A;simpa using ha
      · change z+-w+(b-(z+-w))∈B;simpa using hb
      rw [show half (a-(z+w)) (b-(z+-w))=half a b-z by unfold half;module,he]
      abel
    rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨z+w+a,ha,z+-w+b,hb,by unfold half;module⟩

theorem center_twice (A : Set (Space n)) (w z : Space n) :
    NJ.center (NJ.center A w) z=NJ.center A (z+w) := by
  ext x
  change w+(z+x)∈A ↔ z+w+x∈A
  rw [←add_assoc,add_comm w z]

theorem reflect_dist (hc : PR.Solid C) (hm : C=mid A B) (ht : 0≤t)
    (ha : ∀ x∈C, ∃ y∈A, dist x y≤t) (hb : ∀ x∈C, ∃ y∈B, dist x y≤t) :
    hausdorffDist C A≤t := by
  refine hausdorffDist_le_of_mem_dist ht ha ?_
  intro a ha'
  obtain ⟨x,hx,he⟩ := hc.compact.exists_isMinOn hc.nonempty (show Continuous (fun x => dist a x) from continuous_const.dist continuous_id).continuousOn
  obtain ⟨y,hy,hy'⟩ := hb x hx
  have hhalf : half a y∈C := by rw [hm];exact mid_mem ha' hy
  have hh : dist a x ≤ dist a (half a y) := he hhalf
  have hd : dist a (half a y) = 1/2*dist a y := by
    rw [dist_eq_norm,show a-half a y=(1/2:ℝ) • (a-y) by unfold half;module,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),dist_eq_norm]
  rw [hd] at hh
  exact ⟨x,hx,by linarith only [hh,dist_triangle a x y,hy']⟩

theorem reflect (h : Transport A C X Y) (hg : Tight B C G Y)
    (hm : C=mid A B) (ht : 0<t)
    (hv : ∀ x∈C, ∃ y∈G, dist x y≤t ∧ ‖disp X w y‖ ≤ t) :
    hausdorffDist C (NJ.center A w) ≤ 2*t ∧
    hausdorffDist C (NJ.center B (-w)) ≤ 2*t := by
  have ha : ∀ x∈C, ∃ y∈NJ.center A w, dist x y≤2*t := by
    intro x hx
    obtain ⟨y,hy,hd,hh⟩ := hv x hx
    refine ⟨X y-w,?_,(dist_triangle x y _).trans ?_⟩
    · change w+(X y-w)∈A;simpa using h.mem y
    rw [dist_comm y,dist_eq_norm (X y-w) y,show X y-w-y=disp X w y by unfold disp;abel]
    linarith only [hd,hh]
  have hb : ∀ x∈C, ∃ y∈NJ.center B (-w), dist x y≤2*t := by
    intro x hx
    obtain ⟨y,hy,hd,hh⟩ := hv x hx
    refine ⟨Y y+w,?_,(dist_triangle x y _).trans ?_⟩
    · change -w+(Y y+w)∈B;simpa using hg.mem y hy
    have hu := h.sum y
    rw [two_smul] at hu
    have hu' : Y y+w-y= -disp X w y := by
      rw [show Y y=y+y-X y by rw [←hu];abel]
      unfold disp
      abel
    rw [dist_comm y,dist_eq_norm (Y y+w) y,hu',norm_neg]
    linarith only [hd,hh]
  have he := raw_mid hm 0 w
  rw [center_id,zero_add,zero_add] at he
  exact ⟨reflect_dist h.c he (by positivity) ha hb,
    reflect_dist h.c (he.trans (mid_comm _ _)) (by positivity) hb ha⟩

end Planar.OP
