import OWSequence
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
variable {n : ℕ} {s u v y l p q t α β : ℝ}
  {f : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {A B C : Set (Space n)}

/-- The actual section in the common affine frame. Its radius scale is
the secant through u,v, so the volume need not be one. -/
def slice (s u v : ℝ) (f : Space n → ℝ) (e : Space n ≃L[ℝ] Space n)
    (o w z : Space n) (y : ℝ) :=
  NJ.center (LT.aff e o '' JGTV.H s u v f 0 y)
    (z+(2*OP.alpha s u v (JS.offsetF s u v f) y-1) • w)

theorem slice_vol (he : MeasurePreserving e volume volume)
    (s u v : ℝ) (f : Space n → ℝ) (o w z : Space n) (y : ℝ) :
    volume.real (slice s u v f e o w z y) = volume.real (H s u v f 0 y) := by
  rw [slice,center_vol,volume_aff he]

theorem slice_solid (hf : Law s f) (hk : 0<slopeF s u v f) (hc : 0≤offsetF s u v f)
    (he : MeasurePreserving e volume volume) (o w z : Space n) (hy : 0<y) :
    PR.Solid (slice s u v f e o w z y) :=
  center_body (solid_aff he o (HG.body_solid hf (scale_pos hf hk) hc 0 (MT.T_mem s hy))) _

end Planar.BAP
