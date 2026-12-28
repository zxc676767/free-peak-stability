import BCWFrame

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BCU
open Dimension NP BAP BCF BCW
variable {n : ℕ} {F K : Set (Space (n+1))}
  {e e' : NI.Chart n} {p : Space (n+1)} {b z z' : ℝ} {l : Dual (n+1)}

def prism (F : Set (Space (n+1))) (p : Space (n+1)) :=
  (fun q : Space (n+1) × ℝ => q.1+q.2 • p) '' (F ×ˢ Icc (0:ℝ) 1)

theorem compact_prism (hf : IsCompact F) (p : Space (n+1)) : IsCompact (prism F p) :=
  (hf.prod isCompact_Icc).image (by fun_prop)

theorem compact_tangent (hf : IsCompact F) (e : NI.Chart n) :
    IsCompact (tangential e F) := hf.image e.continuous.snd

/-- Each horizontal slice is a translate of the original projected face. -/
theorem slice (he : ∀ x, (e x).1=l x) (hf : ∀ x∈F, l x=b) (hp : l p=1) (r : ℝ) :
    (fun y => (r,y)) ⁻¹' (e '' prism F p) =
    (fun y => y + -((r-b) • (e p).2)) ⁻¹'
      ((fun y => (r,y)) ⁻¹' (Icc b (b+1) ×ˢ tangential e F)) := by
  ext y
  constructor
  · rintro ⟨_,⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,h⟩
    change e (x+t • p)=(r,y) at h
    rw [map_add,map_smul] at h
    have hr : b+t=r := by
      simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,he,hf x hx,hp,mul_one] using
        congrArg Prod.fst h
    have hy : (e x).2+t • (e p).2=y := congrArg Prod.snd h
    refine ⟨⟨by linarith only [ht.1,hr],by linarith only [ht.2,hr]⟩,x,hx,?_⟩
    change (e x).2=y + -((r-b) • (e p).2)
    rw [←hr,add_sub_cancel_left,←hy,add_neg_cancel_right]
  rintro ⟨hr,x,hx,hy⟩
  change r∈Icc b (b+1) at hr
  change (e x).2=y + -((r-b) • (e p).2) at hy
  refine ⟨_,⟨(x,r-b),⟨hx,sub_nonneg.mpr hr.1,sub_le_iff_le_add'.mpr hr.2⟩,rfl⟩,?_⟩
  change e (x+(r-b) • p)=(r,y)
  rw [map_add,map_smul]
  exact Prod.ext (by simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,he,hf x hx,hp,mul_one];ring)
    (by simp only [Prod.snd_add,Prod.smul_snd,hy,add_neg_cancel_right,neg_add_cancel_right])

theorem prism_volume (he : ∀ x, (e x).1=l x) (hf : ∀ x∈F, l x=b)
    (hp : l p=1) (hc : IsCompact F) :
    volume (e '' prism F p)=volume (tangential e F) := by
  have hv : volume (e '' prism F p) = volume (Icc b (b+1) ×ˢ tangential e F) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply ((compact_prism hc p).image e.continuous).measurableSet,
      Measure.prod_apply (isCompact_Icc.prod (compact_tangent hc e)).measurableSet]
    apply lintegral_congr
    intro r
    rw [slice he hf hp,measure_preimage_add_right]
  rw [hv,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    add_sub_cancel_left,ENNReal.ofReal_one,one_mul]

end Planar.BCU

