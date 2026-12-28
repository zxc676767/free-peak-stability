import BCHScale
import BCWFlat
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCH
open Dimension BAP
variable {n : ℕ} {e : NI.Chart n} {z a b c t : ℝ}
  {A : Set (Space (n+1))} {F G : Set (Space n)} {p : Space n}


open BCW BBF
variable {K : Set (Space (n+1))} {l : NP.Dual (n+1)}

def foot (w : Patch K l) := (fun y => (w.e w.q).2 + y) '' w.F

theorem foot_section (w : Patch K l) (hz : l w.q=0) (u : Space n) (hu : u∈foot w)
    (v : ℝ) (hv : v∈Icc (-w.a) w.a) :
    w.e.symm (v,u)∈w.region := by
  obtain ⟨y,hy,rfl⟩ := hu
  refine ⟨w.e.symm (v,y),?_,?_⟩
  · rw [window,mem_preimage,w.e.apply_symm_apply]
    exact ⟨hv,hy⟩
  apply w.e.injective
  rw [map_add,w.e.apply_symm_apply,w.e.apply_symm_apply]
  exact Prod.ext (by rw [Prod.fst_add,w.he,hz,zero_add]) rfl

theorem foot_upper (w : Patch K l) : ∀ x∈w.region, (w.e x).2∈foot w := by
  rintro _ ⟨x,hx,rfl⟩
  rw [map_add,Prod.snd_add]
  exact ⟨_,hx.2,rfl⟩

theorem foot_image (w : Patch K l) (hz : l w.q=0) :
    (fun x => (w.e x).2) '' w.region = foot w := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact foot_upper w x hx
  intro y hy
  exact ⟨_,foot_section w hz y hy 0 ⟨neg_nonpos.mpr w.ha.le,w.ha.le⟩,by
    simp only [w.e.apply_symm_apply]⟩

def shadow (w : Patch K l) := fan ((fun y => (w.e w.q).2 + y) '' w.F)

theorem foot_compact (w : Patch K l) : IsCompact (foot w) :=
  w.hF.image (continuous_const.add continuous_id)

theorem foot_convex (w : Patch K l) : Convex ℝ (foot w) := w.hv.translate _

theorem center_mem (w : Patch K l) : (w.e w.q).2 ∈ foot w := ⟨0,w.h0,add_zero _⟩

theorem shadow_compact (w : Patch K l) : IsCompact (shadow w) :=
  fan_compact (foot_compact w) (foot_convex w) ⟨_,center_mem w⟩

theorem shadow_bound (w : Patch K l) : volume.real w.F ≤ volume.real (shadow w) := by
  have he : volume.real (foot w) = volume.real w.F := PR.vol_translate _ _
  rw [←he]
  exact measureReal_mono (base (foot w)) (shadow_compact w).measure_lt_top.ne

theorem patch_derivative (w : Patch K l) (hz : l w.q=0) :
    HasDerivAt (fun b : ℝ => volume.real (fan w.region ∩ {x | (w.e x).1≤b}))
      (volume.real (shadow w)/w.z) 0 := by
  obtain ⟨hc,hv,_⟩ := BCW.properties w
  exact hull_derivative w.hj w.hz hc hv (foot_compact w) (foot_convex w) (foot_upper w)
    (fun u hu => foot_section w hz u hu 0 ⟨neg_nonpos.mpr w.ha.le,w.ha.le⟩)
    w.ha ⟨_,foot_section w hz _ (center_mem w)⟩

/-- The coefficient on each contracted fan uses the enlarged tangential
base, independent of whether the original patch meets the origin. -/
theorem patch_scaled (w : Patch K l) (hz : l w.q=0) (ht : 0<t) :
    HasDerivAt (fun b : ℝ => volume.real ((t • fan w.region) ∩ {x | (w.e x).1≤b}))
      (volume.real (shadow w)/w.z*t^n) 0 :=
  scaled (e:=w.e) (A:=fan w.region) (patch_derivative w hz) ht

end Planar.BCH
