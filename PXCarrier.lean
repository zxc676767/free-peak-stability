import PXEnds

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

open Curve

theorem vertical_body (hd : 0≤d) : KL.Body (vertical d) :=
  ⟨isCompact_singleton.prod isCompact_Icc,(convex_singleton _).prod (convex_Icc _ _),
    ⟨0,vertical_mem.mpr ⟨rfl,le_rfl,hd⟩⟩⟩

theorem vertical_general (hd : 0≤d) (hA : KL.Body A) :
    2*KL.mixed A (vertical d) = d * LP.right A - d * LP.left A := by
  have hv := vertical_body hd
  obtain ⟨F⟩ := KL.face_exists hv.compact hv.convex hv.nonempty KL.up
  obtain ⟨G⟩ := KL.face_exists hv.compact hv.convex hv.nonempty KL.down
  have h (Y : KG.E →ₗ[ℝ] ℝ) (H : KL.Face (vertical d) Y) : H.l=0 ∧ H.r=0 := by
    obtain ⟨x,hx,he,_⟩ := H.att _ (left_mem_Icc.mpr H.lr)
    obtain ⟨y,hy,hf,_⟩ := H.att _ (right_mem_Icc.mpr H.lr)
    exact ⟨he.symm.trans (vertical_mem.mp hx).1,hf.symm.trans (vertical_mem.mp hy).1⟩
  have hh : F.F 0+G.F 0 = d := by
    have hu := KL.section_length F G (left_mem_Icc.mpr F.lr)
    have hy : Prod.mk 0 ⁻¹' vertical d = Icc 0 d := by ext t;simp [vertical]
    rwa [(h _ F).1,KG.length,hy,Real.volume_real_Icc,sub_zero,max_eq_left hd] at hu
  have he (ω : Index) : (surfaceData F G).obs A ω =
      wall 3 d ω*LP.right A-wall 2 d ω*LP.left A := by
    simp [Data.obs,Chain.density,surfaceData,graph,(h _ F).1,(h _ F).2,(h _ G).1,
      (h _ G).2,hh,LP.unit,tag]
  rw [surface_eq F G hA]
  simp_rw [he]
  rw [integral_sub ((wall_int _ _).mul_const _) ((wall_int _ _).mul_const _),
    integral_mul_const,integral_mul_const,wall_eval,wall_eval]

def carrier (S : KG.Profile A) := surfaceData (KL.upper S) (KL.lower S)

theorem carrier_surface (S : KG.Profile (e ⁻¹' X)) (he : MeasurePreserving e volume volume)
    (hX : LH.Body X) (x : Space 2) : (carrier S).surface e (move x X) := by
  refine ⟨Curve.balanced _ _,fun B hB => ?_⟩
  rw [move_mixed,← LH.pull hB hX he]
  exact surface_eq _ _ (hB.pre e)

theorem carrier_ends (S : KG.Profile A) :
    (carrier S).l = wall 2 (size S 0) ∧ (carrier S).r = wall 3 (size S 1) := by
  have ht : KL.coord S S.left = 0 := by simp [KL.coord]
  have hu : KL.coord S (S.left+S.width) = 1 := by simp [KL.coord,S.pos.ne']
  simp only [carrier,surfaceData,KL.upper,KL.lower,Function.comp_apply,ht,hu,size,true_and]

def tilt (S : KG.Profile A) (d : ℝ) (ω : Index) :=
  if ω.1=2 then d / size S 0 else if ω.1=3 then d / size S 1 else 0

end Planar.PX
