import XSArea
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XS
open Dimension ND Ref BP BL PR LB
variable {s u γ m a b d r t y c p D η τ C : ℝ} {f g : E → ℝ} {x z : E}
  {A : Set KG.E} {S : KG.Profile A} {K X : Set E} {U V₁ : ℝ → ℝ}

def flat (A : Set KG.E) := splitE '' OK.down (pull A)

theorem flat_pull (A : Set KG.E) : pull (flat A)=OK.down (pull A) :=
  preimage_image_eq _ splitE.injective

theorem flat_mem (q : KG.E) : q∈flat A ↔
    ∃ a∈A, ∃ b∈A, a.1=q.1 ∧ b.1=q.1 ∧ 0≤q.2 ∧ q.2=b.2-a.2 := by
  constructor
  · rintro ⟨z,⟨a,ha,b,hb,hx,hy,hz,he⟩,rfl⟩
    exact ⟨splitE a,ha,splitE b,hb,hx,hy,hz,he⟩
  rintro ⟨a,ha,b,hb,hx,hy,hz,he⟩
  refine ⟨Patch.point q.1 q.2,⟨Patch.point a.1 a.2,ha,Patch.point b.1 b.2,hb,hx,hy,hz,he⟩,rfl⟩

theorem flat_compact (S : KG.Profile A) : IsCompact (flat A) :=
  (OK.down_compact (compact_pull S.compact)).image
    (show Continuous splitE from (LB.proj 0).prodMk (LB.proj 1))

theorem flat_vol (S : KG.Profile A) (hv : volume.real A=1) :
    volume.real (flat A)=1 := by
  rw [← vol_pull (flat_compact S),flat_pull,OK.down_vol (compact_pull S.compact) (solid S hv).convex,
    vol_pull S.compact,hv]

theorem flat_slice (S : KG.Profile A) (ht : t∈Icc (0:ℝ) 1) (y : ℝ) :
    (S.left+S.width*t,y)∈flat A ↔ y∈Icc 0 (S.hi t + S.lo t) := by
  rw [flat_mem]
  constructor
  · rintro ⟨⟨a,b⟩,ha,⟨c,d⟩,hb,h₁,h₂,hy,h⟩
    change a=S.left+S.width*t at h₁
    change c=S.left+S.width*t at h₂
    change y=d-b at h
    rw [h₁] at ha
    rw [h₂] at hb
    exact ⟨hy,by linarith only [h,((S.slice t ht _).mp ha).1,((S.slice t ht _).mp hb).2]⟩
  rintro ⟨ha,hb⟩
  exact ⟨_,(S.slice t ht _).mpr (left_mem_Icc.mpr (S.edge t ht)),_,
    (S.slice t ht (y-S.lo t)).mpr ⟨by linarith,by linarith⟩,rfl,rfl,ha,
    by change y=y-S.lo t- -S.lo t; ring⟩

def flattened (S : KG.Profile A) (hv : volume.real A=1) : KG.Profile (flat A) where
  left := S.left
  width := S.width
  pos := S.pos
  hi := fun t => S.hi t+S.lo t
  lo := fun _ => 0
  compact := flat_compact S
  convex := by
    intro x hx y hy a b ha hb he
    obtain ⟨q,hq,rfl⟩ := hx
    obtain ⟨p,hp,rfl⟩ := hy
    exact ⟨_,OK.down_convex (solid S hv).convex hq hp ha hb he,rfl⟩
  support := by
    intro q hq
    obtain ⟨a,ha,_,_,he,_⟩ := (flat_mem _).mp hq
    exact he ▸ S.support a ha
  edge := fun t ht => by linarith only [S.edge t ht]
  slice := fun t ht y => by simpa only [neg_zero] using flat_slice S ht y
  concaveHi := S.concaveHi.add S.concaveLo
  concaveLo := concaveOn_const 0 (convex_Icc _ _)
  measHi := S.measHi.add S.measLo
  measLo := measurable_const
  intHi := S.intHi.add S.intLo
  intLo := integrable_zero _ _ _
  area := by simpa [flat_vol S hv,hv] using S.area

end Planar.XS
