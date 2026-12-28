import PJCone

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PJ
open Dimension NP NJ KY LD LY OD
variable {G : Profile₂} {p : Dual 2} {a b x y z : Space 2}
  {S : Set (Space 2)} {t : ℝ} {ω : Dir 2}

/-- In a supporting chart the second coordinate orders the entire face,
including the case of a singleton. -/
theorem facet_segment (hx : x ∈ G.body) (hp : p x = 1) :
    ∃ a b, facet G p = segment ℝ a b := by
  have hn : p ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨E,hE,_⟩ := NI.chart_exists (n:=1) hn
  let f (y : Space 2) := (E y).2 0
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : (facet G p).Nonempty := ⟨x,hx,hp⟩
  obtain ⟨a,ha,hmin⟩ := (facet_compact G p).exists_isMinOn h₀ hf.continuousOn
  obtain ⟨b,hb,hmax⟩ := (facet_compact G p).exists_isMaxOn h₀ hf.continuousOn
  have hcv : Convex ℝ (facet G p) := by
    intro y hy z hz c d hc hd hcd
    refine ⟨G.hc hy.1 hz.1 hc hd hcd,?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hy.2,hz.2,mul_one,mul_one,hcd]
  refine ⟨a,b,Subset.antisymm ?_ (hcv.segment_subset ha hb)⟩
  intro y hy
  have hl : f a ≤ f y := hmin hy
  have hu : f y ≤ f b := hmax hy
  obtain ⟨r,hr,he⟩ : ∃ r ∈ Icc (0:ℝ) 1, (1-r)*f a+r*f b=f y := by
    rcases (hl.trans hu).eq_or_lt with h|h
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      simp only [sub_zero,one_mul,zero_mul,add_zero]
      exact le_antisymm hl (hu.trans_eq h.symm)
    refine ⟨(f y-f a)/(f b-f a),⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hu _)⟩,?_⟩
    field_simp [(sub_pos.mpr h).ne']
    ring
  rw [segment_eq_image]
  refine ⟨r,hr,E.injective ?_⟩
  apply Prod.ext
  · simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,hE,smul_eq_mul,ha.2,hb.2,hy.2,mul_one,sub_add_cancel]
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa only [map_add,map_smul,Prod.snd_add,Prod.smul_snd,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul] using he

end Planar.PJ
