import BEMBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}


theorem lin_diff (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    OQ.linear K X Y=lin K Y-lin K X := by
  rw [(coeff hk hx).1,(coeff hk hy).1,add_sub_add_left_eq_sub]
  rfl

theorem diag (hk : PR.Solid K) : (path K K).derivative.eval 0=0 := by
  have hh := OU.homothetic_path (s:=0) (r:=0) hk hk hk (by norm_num) le_rfl
    (fun p => by ring)
  simpa using (OU.reparam hh.1 hh.2).1

theorem add (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    lin K (X+Y)=lin K X+lin K Y := by
  have h := (invariant hk (sum_solid hk hx) (sum_solid hk (sum_solid hx hy)) hk
    (sum_solid hk hy) (fun p => by
      rw [sum_read hk hx,sum_read hk (sum_solid hx hy),sum_read hx hy,sum_read hk hy]
      ring)).1
  unfold OQ.linear at h
  unfold lin poly
  linarith only [h,diag hk]

theorem scale (hk : PR.Solid K) (hx : PR.Solid X) (hr : 0<r) :
    lin K (r • X)=r*lin K X ∧ quad K (r • X)=r^2*quad K X := by
  have hh := OU.homothetic_path (s:=r) (r:=r) hk hx (sum_solid hk (solid_scaled hx hr))
    (by linarith) hr.le (fun p => by rw [sum_read hk (solid_scaled hx hr),sup_scaled hx hr];ring)
  obtain ⟨hl,hq⟩ := OU.reparam hh.1 hh.2
  rw [OQ.start hk hx] at hl hq
  rw [(coeff hk hx).1,(coeff hk hx).2]
  unfold lin quad poly
  rw [hl,hq]
  constructor <;> ring

end Planar.BEM
