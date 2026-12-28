import PGData
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PG
open Dimension NP KG KL.Plane OA OC LP
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b w : Ω → ℝ} {e : E ≃L[ℝ] Space 2} {R : ℝ} {U : Dual 2 → ℝ}

theorem balance (M : LP.Data μ) (hw : LP.Weight μ w R)
    (h : ∀ x, (∫ ω, w ω*angular M e (fun p => p x) ω ∂μ)=0) :
    M.balanced w := by
  constructor
  · have hu := h (e (0,1))
    have he : (fun ω => w ω*angular M e (fun p => p (e (0,1))) ω) =
        fun ω => w ω*M.U.m ω-w ω*M.D.m ω := by
      funext ω
      simp [angular,form]
      ring
    rw [he,integral_sub (hw.int M.U.mass) (hw.int M.D.mass)] at hu
    exact sub_eq_zero.mp hu
  have hu := h (e (1,0))
  have he : (fun ω => w ω*angular M e (fun p => p (e (1,0))) ω) =
      fun ω => w ω*M.r ω-(w ω*M.l ω+w ω*(M.U.τ ω*M.U.m ω)+w ω*(M.D.τ ω*M.D.m ω)) := by
    funext ω
    simp [angular,form]
    ring
  have hl := hw.int M.il
  have hv := hw.int M.U.moment
  have hd := hw.int M.D.moment
  have h₁ : Integrable (fun ω => w ω*M.l ω+w ω*(M.U.τ ω*M.U.m ω)) μ := hl.add hv
  have h₂ : Integrable (fun ω => w ω*M.l ω+w ω*(M.U.τ ω*M.U.m ω)+w ω*(M.D.τ ω*M.D.m ω)) μ :=
    h₁.add hd
  rw [he,integral_sub (hw.int M.ir) h₂,integral_add h₁ hd,
    integral_add hl hv] at hu
  exact (sub_eq_zero.mp hu).symm
end Planar.PG
