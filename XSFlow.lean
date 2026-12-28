import XSBase
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

theorem valid (S : KG.Profile A) (hv : volume.real A=1) (hz : 0∈A) (hg : 0≤γ) :
    NL.Flow (body A γ) := by
  have hγ : (0:KG.E)∈PX.vertical γ := PX.vertical_mem.mpr ⟨rfl,le_rfl,hg⟩
  refine ⟨body_compact S.compact γ,?_,?_,?_,?_,?_⟩
  · rintro t u h x ⟨ht,y,hy,z,hz',he⟩
    exact ⟨ht.trans h,_,mono_smul S hz ht h hy,z,hz',he⟩
  · intro p
    letI : CompactSpace A := isCompact_iff_compactSpace.mp S.compact
    let B : Set (ℝ × A) := {q | splitE p - q.1 • (q.2 : KG.E) ∈ PX.vertical γ}
    have hb : IsClosed B := (isClosed_singleton.prod isClosed_Icc).preimage
      (continuous_const.sub (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
    have he : {t | p∈body A γ t} = Ici 0 ∩ Prod.fst '' B := by
      ext t
      constructor
      · rintro ⟨ht,_,⟨a,ha,rfl⟩,b,hb',he⟩
        refine ⟨ht,(t,⟨a,ha⟩),?_,rfl⟩
        change splitE p - t • a ∈ PX.vertical γ
        rw [←he,add_sub_cancel_left]
        exact hb'
      rintro ⟨ht,⟨t,a⟩,ha,rfl⟩
      exact ⟨ht,_,⟨a,a.property,rfl⟩,_,ha,add_sub_cancel _ _⟩
    rw [he]
    exact isClosed_Ici.inter (isClosedMap_fst_of_compactSpace B hb)
  · rintro t u a b p q ⟨ht,_,⟨x,hx,rfl⟩,v,hv',he⟩ ⟨hu,_,⟨y,hy,rfl⟩,w,hw,he'⟩ ha hb hab
    have h : a • (t • x)+b • (u • y) ∈ (a*t+b*u) • A := by
      rw [S.convex.add_smul (mul_nonneg ha ht) (mul_nonneg hb hu),smul_smul,smul_smul]
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hu),_,h,_,
      (PX.vertical_body hg).convex hv' hw ha hb hab,?_⟩
    change _ = a • splitE p + b • splitE q
    rw [←he,←he',smul_add,smul_add]
    abel
  · exact ⟨0,le_rfl,_,⟨0,hz,rfl⟩,0,hγ,by simp; rfl⟩
  refine ⟨1,one_pos,(solid S hv).pos.trans_le (measureReal_mono ?_
    (body_compact S.compact γ 1).measure_lt_top.ne)⟩
  exact fun x hx => ⟨zero_le_one,_,⟨splitE x,hx,rfl⟩,0,hγ,by simp⟩

end Planar.XS
