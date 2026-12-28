import PXWidth

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

theorem rebase (P J : Set (Space 2)) (a : Space 2) :
    move a P + move (-a) J = P+J := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,by dsimp only;abel⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by dsimp only;abel⟩

theorem size_floor (S : KG.Profile A) (hd : 0 ≤ d) (hR : 0<R)
    (hs : vertical d + D = R • A) (ht : t ∈ Icc (0:ℝ) 1) :
    d ≤ R * size S t := by
  have hm : R • (S.left+S.width*t,S.hi t) ∈ vertical d + D := by
    rw [hs]
    exact Set.smul_mem_smul_set (S.top ht)
  obtain ⟨v,hv,u,hu,he⟩ := hm
  have hu₁ : u.1=R*(S.left+S.width*t) := by
    simpa only [Prod.fst_add,(vertical_mem.mp hv).1,zero_add,Prod.smul_fst,smul_eq_mul]
      using congrArg Prod.fst he
  have hf (z : ℝ) (hz : z∈Icc 0 d) : z+u.2 ∈ Icc (R*(-S.lo t)) (R*S.hi t) := by
    have hmem := Set.add_mem_add ((vertical_mem (z:=(0,z)) (d:=d)).mpr ⟨rfl,hz⟩) hu
    rw [hs] at hmem
    obtain ⟨w,hw,he⟩ := hmem
    have hw₁ : w.1=S.left+S.width*t := by
      apply mul_left_cancel₀ hR.ne'
      simpa only [Prod.smul_fst,smul_eq_mul,Prod.fst_add,zero_add,hu₁] using congrArg Prod.fst he
    have hw₂ : R*w.2=z+u.2 := congrArg Prod.snd he
    have hb := (S.slice t ht w.2).mp (by rw [← hw₁];exact hw)
    rw [← hw₂]
    exact ⟨mul_le_mul_of_nonneg_left hb.1 hR.le,mul_le_mul_of_nonneg_left hb.2 hR.le⟩
  unfold size
  linarith only [(hf 0 ⟨le_rfl,hd⟩).1,(hf d ⟨hd,le_rfl⟩).2]

theorem split_floor (hs : segment ℝ a b+J=R • X) (hR : 0<R)
    (he : e (0,d)=b-a) (hd : 0<d) (S : KG.Profile (e ⁻¹' X)) :
    ∀ t ∈ Icc (0:ℝ) 1, d ≤ R*size S t := by
  rw [← rebase _ _ a] at hs
  have hh := congrArg (fun A => e ⁻¹' A) hs
  dsimp only at hh
  rw [pre_add,vertical_pre hd he,pre_smul] at hh
  exact fun _ ht => size_floor S hd.le hR hh ht

end Planar.PX
