import OCForm
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OC
open Dimension NP KG KL.Plane OA
variable {A B C P K : Set (Space 2)} {e : E ≃L[ℝ] Space 2}
  {δ R : ℝ} {w : Space 2} {p : Dual 2}
open LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {b : Ω → ℝ}

theorem shifted (ha : PR.Solid A) (w : Space 2) (p : Dual 2) :
    supVal (move w A) p=supVal A p-p w := by
  obtain ⟨x,hx,he,hm⟩ := sup_bound ha p
  rw [he,← map_sub]
  apply IsGreatest.csSup_eq
  refine ⟨⟨x-w,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  simp only [map_sub]
  linarith only [hm _ hy]

def act (M : LP.Data μ) (e : E ≃L[ℝ] Space 2) (b : Ω → ℝ) (u : Dual 2 → ℝ) (ω : Ω) :=
  b ω*angular M e u ω

theorem formula (ha : PR.Solid A) (hb : PR.Solid B) (w : Space 2) (δ : ℝ) :
    act M e b (pairChange A B w δ) = fun ω =>
    (b ω*M.obs (e ⁻¹' move w A) ω-b ω*M.obs (e ⁻¹' move (-w) B) ω)/(2*δ) := by
  funext ω
  rw [← angular_support M e (move_body (LH.body ha) w),
    ← angular_support M e (move_body (LH.body hb) (-w))]
  simp only [act,angular,pairChange,shifted ha,shifted hb,map_neg]
  ring

theorem formula_int (ha : PR.Solid A) (hb : PR.Solid B) (w : Space 2) (δ : ℝ)
    (hw : Weight μ b R) : Integrable (act M e b (pairChange A B w δ)) μ := by
  rw [formula ha hb]
  exact ((hw.int (M.int ((move_body (LH.body ha) _).pre e))).sub
    (hw.int (M.int ((move_body (LH.body hb) _).pre e)))).div_const _

theorem paired (ha : PR.Solid A) (hb : PR.Solid B) (w : Space 2) (δ : ℝ)
    (hw : Weight μ b R) (ht : M.test e b P) :
    (∫ ω, act M e b (pairChange A B w δ) ω ∂μ)=(mixed A P-mixed B P)/δ := by
  have hl := move_body (LH.body ha) w
  have hr := move_body (LH.body hb) (-w)
  rw [formula ha hb,integral_div,integral_sub (hw.int (M.int (hl.pre e)))
    (hw.int (M.int (hr.pre e))),← ht _ hl,← ht _ hr,LH.symm _ P,move_mixed,
    LH.symm (move _ _) P,move_mixed,LH.symm P A,LH.symm P B]
  ring

end Planar.OC
