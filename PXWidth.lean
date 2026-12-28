import PXFrame

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

def size (S : KG.Profile A) (t : ℝ) := S.hi t + S.lo t

theorem size_nonneg (S : KG.Profile A) (ht : t∈Icc (0:ℝ) 1) : 0 ≤ size S t :=
  neg_le_iff_add_nonneg.mp (S.edge _ ht)

theorem vertical_slice (S : KG.Profile A) (hd : 0≤d) (ht : t ∈ Icc (0:ℝ) 1) :
    Prod.mk (S.left+S.width*t) ⁻¹' (A+vertical d) = Icc (-S.lo t) (S.hi t+d) := by
  ext y
  constructor
  · rintro ⟨x,hx,z,hz,he⟩
    obtain ⟨hz₀,hz₁,hz₂⟩ := vertical_mem.mp hz
    have hx' : x.1 = S.left+S.width*t := by
      simpa only [Prod.fst_add,hz₀,add_zero] using congrArg Prod.fst he
    have hu := (S.slice t ht x.2).mp (by rw [← hx'];exact hx)
    have hy : x.2+z.2=y := congrArg Prod.snd he
    exact ⟨by linarith only [hy,hz₁,hu.1],by linarith only [hy,hz₂,hu.2]⟩
  rintro ⟨hl,hu⟩
  rcases le_total y (S.hi t) with h|h
  · exact ⟨_,(S.slice t ht y).mpr ⟨hl,h⟩,0,vertical_mem.mpr ⟨rfl,le_rfl,hd⟩,add_zero _⟩
  exact ⟨_,S.top ht,(0,y-S.hi t),vertical_mem.mpr ⟨rfl,sub_nonneg.mpr h,by
    change y-S.hi t ≤ d;linarith⟩,Prod.ext (add_zero _) (add_sub_cancel _ _)⟩

theorem vertical_mixed (S : KG.Profile A) (hd : 0 ≤ d) :
    2 * KL.mixed A (vertical d) = S.width*d := by
  have hk : IsCompact (A+vertical d) :=
    S.compact.add (isCompact_singleton.prod isCompact_Icc)
  have hr : ∀ z ∈ A+vertical d, z.1∈Icc S.left (S.left+S.width) := by
    rintro _ ⟨x,hx,v,hv,rfl⟩
    rw [Prod.fst_add,(vertical_mem.mp hv).1,add_zero]
    exact S.support x hx
  have ha := (area_on hk.measurableSet hk.measure_lt_top.ne S.pos hr).2
  have h : EqOn (fun t => length (A+vertical d) (S.left+S.width*t))
      (fun t => (S.hi t+S.lo t)+d) (Icc (0:ℝ) 1) := by
    intro t ht
    have hl := S.edge t ht
    dsimp only [length]
    rw [vertical_slice S hd ht,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  have hi : IntegrableOn (fun t => S.hi t+S.lo t) (Icc (0:ℝ) 1) := S.intHi.add S.intLo
  rw [setIntegral_congr_fun measurableSet_Icc h,integral_add hi
    (integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)),setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul,add_mul,S.area] at ha
  rw [KL.mixed,← ha,vertical_vol]
  norm_num
  ring

theorem width_eq (hx : PR.Solid X) (he : MeasurePreserving e volume volume)
    (hd : 0 < d) (he' : e (0,d) = b-a)
    (hp : LH.Body (segment ℝ a b)) (S : KG.Profile (e ⁻¹' X)) : S.width*d = 2 * mixed X (segment ℝ a b) := by
  rw [← vertical_mixed S hd.le,← vertical_pre hd he',LH.pull (LH.body hx) (move_body hp _) he,
    move_mixed]

end Planar.PX
