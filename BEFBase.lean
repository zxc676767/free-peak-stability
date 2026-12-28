import BDFArea
import OUVolume
import OPFace
import OQDecompose

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

def sectionAt (A : Set (Space (n+1))) (F : NN.Frame l) :=
  BCF.tangential F.e (OP.face A l)

def mass (A : Set (Space (n+1))) (F : NN.Frame l) :=
  volume.real (sectionAt A F)/F.jac

theorem mass_nn (A : Set (Space (n+1))) (F : NN.Frame l) : 0≤mass A F :=
  div_nonneg measureReal_nonneg F.pos.le

theorem section_info (ha : PR.Solid A) (F : NN.Frame l) : Summand (sectionAt A F) := by
  refine ⟨(OP.face_compact ha l).image F.e.continuous.snd,?_,
    (OP.face_nonempty ha l).image _⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b h₁ h₂ h
  exact ⟨_,OP.face_convex ha l hx hy h₁ h₂ h,by dsimp only; rw [map_add,map_smul,map_smul]; rfl⟩

theorem support (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0≤t) (l : Dual (n+1)) :
    supVal (A+t • B) l = supVal A l+t*supVal B l := by
  rcases ht.eq_or_lt with ht|ht
  · rw [←ht,Set.zero_smul_set hb.nonempty,add_zero,zero_mul,add_zero]
  simpa only [one_smul,one_mul] using OU.layer_support ha hb zero_le_one ht l

theorem face_add (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0≤t) (l : Dual (n+1)) :
    OP.face (A+t • B) l = OP.face A l+t • OP.face B l := by
  rcases ht.eq_or_lt with ht|ht
  · rw [←ht,Set.zero_smul_set hb.nonempty,Set.zero_smul_set (OP.face_nonempty hb l),
      add_zero,add_zero]
  ext z
  constructor
  · rintro ⟨⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,he⟩
    change l (x+t • y)=supVal (A+t • B) l at he
    rw [map_add,map_smul,smul_eq_mul,support ha hb ht.le] at he
    obtain ⟨_,_,hu,h₁⟩ := sup_bound ha l
    obtain ⟨_,_,hv,h₂⟩ := sup_bound hb l
    have h₃ := (h₁ _ hx).trans_eq hu.symm
    have h₄ := (h₂ _ hy).trans_eq hv.symm
    have hu' : l x=supVal A l := by linarith only [he,h₃,mul_le_mul_of_nonneg_left h₄ ht.le]
    have hv' : l y=supVal B l := mul_left_cancel₀ ht.ne' (by linarith only [he,hu'])
    exact ⟨x,⟨hx,hu'⟩,_,⟨y,⟨hy,hv'⟩,rfl⟩,rfl⟩
  rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
  refine ⟨⟨x,hx.1,_,⟨y,hy.1,rfl⟩,rfl⟩,?_⟩
  change l (x+t • y)=supVal (A+t • B) l
  rw [map_add,map_smul,smul_eq_mul,support ha hb ht.le,
    show l x=supVal A l from hx.2,show l y=supVal B l from hy.2]

theorem section_add (ha : PR.Solid A) (hb : PR.Solid B) (ht : 0≤t) (F : NN.Frame l) :
    sectionAt (A+t • B) F=sectionAt A F+t • sectionAt B F := by
  unfold sectionAt
  rw [face_add ha hb ht]
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    dsimp only
    rw [map_add,map_smul]
    rfl
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,by dsimp only; rw [map_add,map_smul]; rfl⟩

theorem mass_cell {ι : Type} {L : ι → Dual (n+1)} {h : ι → ℝ} {i : ι}
    (he : supVal (NI.cell L h) (L i)=h i) (F : NN.Frame (L i)) :
    mass (NI.cell L h) F=F.area h := by
  unfold mass sectionAt OP.face
  rw [he]
  change volume.real (BCF.tangential F.e (BDF.moving L h i))/F.jac=_
  rw [BDF.chart_eq]
  rfl

end Planar.BEF
