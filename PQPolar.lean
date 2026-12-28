import PJResult
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PQ
open Dimension NP NJ KY LD LY OD PJ
variable {G : Profile₂} {p q : Dual 2} {a b x y z : Space 2}
  {A B c t r : ℝ} {ω : Dir 2}

def face (G : Profile₂) (x : Space 2) := {p ∈ bodyPolar G.body | p x = 1}

/-- In the dual plane the contact set is itself a segment. -/
theorem face_segment (h : (face G x).Nonempty) :
    ∃ p q : Dual 2, face G x = segment ℝ p q := by
  let e : Space 2 ≃L[ℝ] Dual 2 :=
    (InnerProductSpace.toDual ℝ (Space 2)).toContinuousLinearEquiv
  let r : Dual 2 →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
  let s := r.comp e.toContinuousLinearMap
  have hn : s ≠ 0 := by
    obtain ⟨p,hp⟩ := h
    have he : s (e.symm p) = 1 := by
      change e (e.symm p) x = 1
      rw [e.apply_symm_apply]
      exact hp.2
    intro hs
    simp [hs] at he
  obtain ⟨T,hT,_⟩ := NI.chart_exists (n:=1) hn
  let E := e.symm.trans T
  have hE (p : Dual 2) : (E p).1 = p x := by
    change (T (e.symm p)).1 = _
    rw [hT]
    change e (e.symm p) x = p x
    rw [e.apply_symm_apply]
  let f (p : Dual 2) := (E p).2 0
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsCompact (face G x) :=
    (bodyPolar_compact G.hi).inter_right (isClosed_eq r.continuous continuous_const)
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn h hf.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn h hf.continuousOn
  have hcv : Convex ℝ (face G x) := by
    intro y hy z hz c d hc hd hcd
    refine ⟨bodyPolar_convex _ hy.1 hz.1 hc hd hcd,?_⟩
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,hy.2,hz.2,mul_one,mul_one,hcd]
  refine ⟨p,q,Subset.antisymm ?_ (hcv.segment_subset hp hq)⟩
  intro y hy
  have hl : f p ≤ f y := hmin hy
  have hu : f y ≤ f q := hmax hy
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Icc (0:ℝ) 1, (1-t)*f p+t*f q=f y := by
    rcases (hl.trans hu).eq_or_lt with hl'|hl'
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      simp only [sub_zero,one_mul,zero_mul,add_zero]
      exact le_antisymm hl (hu.trans_eq hl'.symm)
    refine ⟨(f y-f p)/(f q-f p),⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl'.le),
      (div_le_one (sub_pos.mpr hl')).mpr (sub_le_sub_right hu _)⟩,?_⟩
    field_simp [(sub_pos.mpr hl').ne']
    ring
  rw [segment_eq_image]
  refine ⟨t,ht,E.injective ?_⟩
  apply Prod.ext
  · simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,hE,smul_eq_mul,hp.2,hq.2,hy.2,
      mul_one,sub_add_cancel]
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa only [map_add,map_smul,Prod.snd_add,Prod.smul_snd,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul] using he

end Planar.PQ
