import LLScale
import LKResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

abbrev radius (f : Space (n+1) → ℝ) (t : ℝ) :=
  volume.real (level f t) ^ (1/((n+1:ℕ):ℝ))

theorem radius_pos (hf : Law s f) (ht : 0<t) : 0<radius f t :=
  Real.rpow_pos_of_pos (PR.level_solid hf ht).pos _

theorem base_unit (hf : Law s f) (ht : 0<t) (e : LK.Chart n) :
    LI.base (e ⁻¹' LK.unitLevel f t) =
      (fun x => (radius f t)⁻¹ • x) '' LI.base (e ⁻¹' level f t) := by
  have hr := radius_pos hf ht
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_,⟨radius f t • p,?_,rfl⟩,?_⟩
    · rw [mem_preimage,map_smul]
      exact hp
    exact inv_smul_smul₀ hr.ne' p.1
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  refine ⟨(radius f t)⁻¹ • p,?_,rfl⟩
  change radius f t • e ((radius f t)⁻¹ • p) ∈ level f t
  rw [map_smul,smul_inv_smul₀ hr.ne']
  exact hp

/-- Homothetic projections of the two original superlevel sets. The
ratio is free, and the product coordinates may depend on the density. -/
def Projected (s : ℝ) (f : Space (n+1) → ℝ) :=
  ∃ u v, JS.Roots (n+1) s u v ∧ LK.InChart Homothetic (level f u) (level f v)

theorem norm_projected (hf : Law s f) (h : Projected s f) :
    LK.AtRoots s (LK.InChart Homothetic) f := by
  obtain ⟨u,v,h,e,he,w,r,hr,heq⟩ := h
  have hu := radius_pos hf h.lo
  have hv := radius_pos hf (h.lo.trans h.hi)
  refine ⟨u,v,h,e,he,(radius f u)⁻¹ • w,(radius f u)⁻¹*r*radius f v,by positivity,?_⟩
  rw [base_unit hf h.lo,base_unit hf (h.lo.trans h.hi),heq,image_image,image_image]
  apply congrArg (fun F => F '' LI.base (e ⁻¹' level f v))
  funext x
  rw [smul_add,smul_smul,← smul_smul ((radius f u)⁻¹*r),smul_inv_smul₀ hv.ne']

theorem projected_of_pair (h : JS.Roots (n+1) s u v) (e : LK.Chart n)
    (he : MeasurePreserving e volume volume) {w : LI.Z n} (hr : 0<r)
    (hp : LI.base (e ⁻¹' level f u) =
      (fun x => w+r • x) '' LI.base (e ⁻¹' level f v)) : Projected s f :=
  ⟨u,v,h,e,he,w,r,hr,hp⟩

theorem projected_of_homothety (h : JS.Roots (n+1) s u v) {z : Space (n+1)} (hr : 0<r)
    (heq : level f u = BL.shell (level f v) z r) : Projected s f := by
  obtain ⟨e,he⟩ := LK.chart_exists n
  refine projected_of_pair h e he (w:=(e.symm z).1) hr ?_
  rw [heq]
  ext y
  constructor
  · rintro ⟨p,⟨x,hx,hp⟩,rfl⟩
    have h' : e.symm z+r • e.symm x=p := by
      apply e.injective
      rw [map_add,map_smul,e.apply_symm_apply,e.apply_symm_apply]
      exact hp
    exact ⟨_,⟨e.symm x,by simpa only [mem_preimage,e.apply_symm_apply],rfl⟩,
      congrArg Prod.fst h'⟩
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨e.symm z+r • p,⟨e p,hp,by simp⟩,rfl⟩

end Planar.LL
