import PXWedge
import PXContact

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

theorem wedge_point (M : LP.Data μ) (ω : Ω) (z : KG.E) :
    Tendsto (fun n => M.obs (wedge z n) ω-M.obs (wedge 0 n) ω) atTop
      (𝓝 (M.r ω * max z.1 0 - M.l ω * min z.1 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [wedge_roof z KL.up (.inl rfl) (M.U.τ ω),
    wedge_roof z KL.down (.inr rfl) (M.D.τ ω),wedge_roof 0 KL.up (.inl rfl) (M.U.τ ω),
    wedge_roof 0 KL.down (.inr rfl) (M.D.τ ω)] with n hu hd hu' hd'
  simp only [Data.obs,Chain.density,wedge_right,wedge_left,hu,hd,hu',hd',Prod.fst_zero,
    max_self,min_self,mul_zero]
  ring

theorem wedge_limit (M : LP.Data μ) (z : KG.E) :
    Tendsto (fun n => (∫ ω, M.obs (wedge z n) ω ∂μ) - ∫ ω, M.obs (wedge 0 n) ω ∂μ)
      atTop (𝓝 ((∫ ω, M.r ω ∂μ) * max z.1 0 - (∫ ω, M.l ω ∂μ) * min z.1 0)) := by
  simp_rw [← integral_sub (M.int (wedge_body z _)) (M.int (wedge_body 0 _))]
  rw [← integral_mul_const,← integral_mul_const,← integral_sub (M.ir.mul_const _) (M.il.mul_const _)]
  refine tendsto_integral_of_dominated_convergence (M.obs (wedge z 0)) (fun n =>
    ((M.int (wedge_body z n)).sub (M.int (wedge_body 0 n))).aestronglyMeasurable)
    (M.int (wedge_body _ _)) ?_ (Eventually.of_forall (fun ω => wedge_point M ω z))
  intro n
  filter_upwards [M.ae_goods] with ω hg
  have h := obs_difference (wedge_body 0 n) (wedge_body z n) (wedge_body z 0)
    (wedge_inc z n) (wedge_cover (wedge_body z 0) (wedge_mem z 0).1 (wedge_mem z 0).2.2.2 n) hg
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

def wallCost (A : Set KG.E) (z : KG.E) :=
  KG.length A (LP.right A) * max z.1 0 - KG.length A (LP.left A) * min z.1 0

theorem wall_limit (hA : KL.Body A) (z : KG.E) :
    Tendsto (fun n => 2*KL.mixed (wedge z n) A-2*KL.mixed (wedge 0 n) A)
      atTop (𝓝 (wallCost A z)) := by
  obtain ⟨F⟩ := KL.face_exists hA.compact hA.convex hA.nonempty KL.up
  obtain ⟨G⟩ := KL.face_exists hA.compact hA.convex hA.nonempty KL.down
  simp_rw [Curve.surface_eq F G (wedge_body z _),Curve.surface_eq F G (wedge_body 0 _)]
  have hh := wedge_limit (Curve.surfaceData F G) z
  have hl := KL.section_length F G (left_mem_Icc.mpr F.lr)
  have hr := KL.section_length F G (right_mem_Icc.mpr F.lr)
  simp only [Curve.surfaceData,Curve.wall_eval] at hh
  have he : wallCost A z = (F.F F.r + G.F G.r) * max z.1 0 - (F.F F.l + G.F G.l) * min z.1 0 := by
    rw [wallCost,(range_eq F).1,(range_eq F).2,← (Curve.endpoints F G).1,← (Curve.endpoints F G).2,hl,hr]
  rw [he]
  exact hh

end Planar.PX
