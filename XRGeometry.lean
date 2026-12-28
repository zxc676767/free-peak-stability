import XRWindow

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XR
open Dimension ND Ref BP BL PR LB LB.Patch
variable {A : Set KG.E} {S : KG.Profile A}
  {s c u t γ η L r B D d β H ρ α δ v p : ℝ} {F : Set E}
  {z x : E} {f : ℝ → E} {m : ℝ → ℝ} {Q : ℝ → Set ℝ} {U V : ℝ → ℝ}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

/-- The chord gives an inner trapezoid even for curved graphs. -/
def rise (S : KG.Profile A) := (S.hi 1-S.hi 0)/S.width

theorem chord_mem (h : Anchored S) {u y : ℝ} (hu : u ∈ Icc 0 S.width)
    (hy : y ∈ Icc 0 (S.hi 0 + rise S*u)) : (u,y) ∈ A := by
  have ht : u/S.width ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 S.pos.le,(div_le_one S.pos).mpr hu.2⟩
  have hs := S.slice _ ht y
  rw [h.left,h.base _ ht,neg_zero,zero_add,mul_div_cancel₀ _ S.pos.ne'] at hs
  refine hs.mpr ⟨hy.1,hy.2.trans ?_⟩
  rw [show S.hi 0 + rise S*u = PX.chord S.hi (u/S.width) by
    unfold PX.chord rise; ring]
  exact PX.chord_bound S.concaveHi ht

theorem chord_model (h : Anchored S) (hg : 0≤γ) (ht : 0<t-γ*η)
    (hx : x 0 ∈ Icc 0 (S.width*(t-γ*η)))
    (hy : x 1 ∈ Icc 0 (S.hi 0*(t-γ*η)+rise S*x 0)) :
    x ∈ model A γ η t := by
  have hh : (x 0/(t-γ*η), x 1/(t-γ*η)) ∈ A := by
    apply chord_mem h ⟨div_nonneg hx.1 ht.le,(div_le_iff₀ ht).mpr hx.2⟩
    refine ⟨div_nonneg hy.1 ht.le,(div_le_iff₀ ht).mpr ?_⟩
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
    exact hy.2
  refine ⟨ht.le,_,⟨_,hh,rfl⟩,0,PX.vertical_mem.mpr ⟨rfl,le_rfl,hg⟩,?_⟩
  dsimp only
  rw [add_zero]
  exact Prod.ext (mul_div_cancel₀ _ ht.ne') (mul_div_cancel₀ _ ht.ne')

theorem model_strip (h : Anchored S) (hx : x ∈ model A γ η t) :
    x 0 ∈ Icc 0 (S.width*(t-γ*η)) := by
  obtain ⟨ht,_,⟨u,hu,rfl⟩,v,hv,he⟩ := hx
  have hs := S.support u hu
  rw [h.left,zero_add] at hs
  have he' : x 0 = (t-γ*η)*u.1 := by
    simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,(PX.vertical_mem.mp hv).1,add_zero]
      using (congrArg Prod.fst he).symm
  rw [he',mul_comm S.width]
  exact ⟨mul_nonneg ht hs.1,mul_le_mul_of_nonneg_left hs.2 ht⟩

def far (S : KG.Profile A) (η : ℝ) (z : E) := -η*S.width-z 0

structure Control (S : KG.Profile A) (B η : ℝ) (z : E) : Prop where
  height : |η| ≤ B
  near : |z 0| ≤ B
  far : |XR.far S η z| ≤ B
  lower : |z 1| ≤ B
  upper : |z 1+η*S.hi 0-rise S*z 0| ≤ B

structure Fine (S : KG.Profile A) (δ L : ℝ) : Prop where
  small : 0<δ
  low : 2*δ < S.hi 0
  high : 2*δ < S.hi 1
  pos : 0<L
  unit : L<1
  width : 2*L<S.width
  tilt : (1+|rise S|)*L≤δ

theorem fine (S : KG.Profile A) (hδ : 0<δ) (hl : 2*δ<S.hi 0) (hu : 2*δ<S.hi 1) :
    ∃ L, Fine S δ L := by
  obtain ⟨L,hL,hL'⟩ := exists_between (lt_min zero_lt_one
    (lt_min (half_pos S.pos) (div_pos hδ (show 0<1+|rise S| by positivity))))
  obtain ⟨h₁,h₂,h₃⟩ := (show L<1 ∧ L<S.width/2 ∧ L<δ/(1+|rise S|) from by
    simpa only [lt_min_iff] using hL')
  exact ⟨L,hδ,hl,hu,hL,h₁,by linarith only [h₂],
    by rw [mul_comm];exact ((lt_div_iff₀ (by positivity)).mp h₃).le⟩

end Planar.XR
