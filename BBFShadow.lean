import BBFCoord
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}

variable {K : Set (Space (n+1))} {e : NI.Chart n} {q m : Space (n+1)}

def surface (K : Set (Space (n+1))) (e : NI.Chart n) (h : ℝ) :=
  {y : Space n | e.symm (h,y) ∈ K}

def shadow (K : Set (Space (n+1))) (e : NI.Chart n) (q : Space (n+1)) :=
  {y : Space n | q+e.symm (0,y) ∈ K}

theorem shadow_eq (K : Set (Space (n+1))) (e : NI.Chart n) (q : Space (n+1)) :
    shadow K e q = NJ.center (surface K e (e q).1) (e q).2 := by
  ext x
  change q + e.symm (0,x) ∈ K ↔ e.symm ((e q).1,(e q).2+x) ∈ K
  rw [show ((e q).1,(e q).2+x)=e q+(0,x) by ext <;> simp,map_add,e.symm_apply_apply]

theorem shadow_volume (K : Set (Space (n+1))) (e : NI.Chart n) (q : Space (n+1)) :
    volume.real (shadow K e q)=volume.real (surface K e (e q).1) := by
  rw [shadow_eq, OP.center_vol]

theorem shadow_center (K : Set (Space (n+1))) (e : NI.Chart n) (q m : Space (n+1)) :
    shadow (NJ.center K m) e (q-m)=shadow K e q := by
  ext x
  change m+(q-m+e.symm (0,x)) ∈ K ↔ _
  rw [← add_assoc,add_sub_cancel]
  rfl

theorem shadow_compact (hk : IsCompact K) (e : NI.Chart n) (q : Space (n+1)) :
    IsCompact (shadow K e q) := by
  let D := {x : Space (n+1) | (e x).1=(e q).1}
  have hD : IsClosed D := isClosed_eq (continuous_fst.comp e.continuous) continuous_const
  have he : shadow K e q=(fun x => (e x).2-(e q).2) '' (K∩D) := by
    rw [shadow_eq]
    ext x
    change e.symm ((e q).1,(e q).2+x)∈K ↔ _
    constructor
    · intro hx
      exact ⟨_,⟨hx,by simp [D]⟩,by simp⟩
    rintro ⟨y,⟨hy,hd⟩,rfl⟩
    change (e y).1 = (e q).1 at hd
    rw [add_sub_cancel,←hd,Prod.mk.eta,e.symm_apply_apply]
    exact hy
  rw [he]
  exact (hk.inter_right hD).image ((continuous_snd.comp e.continuous).sub continuous_const)


theorem shadow_convex (hk : Convex ℝ K) (e : NI.Chart n) (q : Space (n+1)) :
    Convex ℝ (shadow K e q) := by
  intro y hy z hz a b ha hb hab
  change q+e.symm (0,a•y+b•z)∈K
  have ht := hk (show q+e.symm (0,y)∈K from hy) (show q+e.symm (0,z)∈K from hz) ha hb hab
  have he : a • ((0:ℝ),y)+b • ((0:ℝ),z)=((0:ℝ),a • y+b • z) := by ext <;> simp
  rw [smul_add,smul_add,add_add_add_comm,←add_smul,hab,one_smul,←map_smul,←map_smul,←map_add,he] at ht
  exact ht

theorem shadow_zero (hq : q∈K) (e : NI.Chart n) : 0 ∈ shadow K e q := by
  change q+e.symm 0∈K
  rwa [map_zero,add_zero]

end Planar.BBF