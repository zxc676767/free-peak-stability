import LPBalance

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Data
variable (M : Data μ) {w : Ω → ℝ} {R : ℝ}

def obs (A : Set E) (ω : Ω) :=
  M.r ω * LP.right A - M.l ω * LP.left A + M.U.density A up ω + M.D.density A down ω

theorem int (hA : KL.Body A) : Integrable (M.obs A) μ :=
  (((M.ir.mul_const _).sub (M.il.mul_const _)).add (M.U.int hA up)).add (M.D.int hA down)

theorem integrate (hA : KL.Body A) (h : Weight μ w R) :
    (∫ ω, w ω * M.obs A ω ∂μ) =
      (∫ ω, w ω*M.r ω ∂μ)*LP.right A - (∫ ω, w ω*M.l ω ∂μ)*LP.left A +
      (∫ ω, w ω*M.U.density A up ω ∂μ) + ∫ ω, w ω*M.D.density A down ω ∂μ := by
  have hl := (h.int M.il).mul_const (LP.left A)
  have hr := (h.int M.ir).mul_const (LP.right A)
  have hu := h.int (M.U.int hA up)
  have hd := h.int (M.D.int hA down)
  have hs : Integrable (fun x => w x*M.r x*LP.right A - w x*M.l x*LP.left A) μ := hr.sub hl
  have ht : Integrable (fun x => w x*M.r x*LP.right A - w x*M.l x*LP.left A +
      w x*M.U.density A up x) μ := hs.add hu
  rw [← integral_mul_const,← integral_mul_const,← integral_sub hr hl,
    ← integral_add hs hu,← integral_add ht hd]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [obs,Pi.add_apply,Pi.sub_apply]
  ring

theorem act (hA : KL.Body A) (h : Weight μ w R) (hb : M.balanced w) :
    (M.build h hb).act A = ∫ ω, w ω * M.obs A ω ∂μ := by
  rw [M.integrate hA h,Fan.act]
  simp only [build,Chain.tip_change,zero_add]
  rw [add_left_comm,← add_assoc,hb.2]
  simp only [Chain.density,Chain.change,mul_left_comm _ (w _) _,zero_add]

/-- Planar Minkowski existence for an arbitrary nonnegative balanced tilt
of an integrable normal measure. The resulting body may degenerate. -/
theorem realize (h : Weight μ w R) (hb : M.balanced w) :
    ∃ B, KL.Body B ∧ ∀ A, KL.Body A →
      2*KL.mixed A B = ∫ ω, w ω * M.obs A ω ∂μ :=
  ⟨(M.build h hb).body,(M.build h hb).valid,fun _ hA =>
    ((M.build h hb).mixed hA).trans (M.act hA h hb)⟩
end Data

end Planar.LP
