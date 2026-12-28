import BEMLinear
import BEMMixed
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}


theorem mixed_add (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y)
    (hz : PR.Solid Z) :
    mixed K X (Y+Z)=mixed K X Y+mixed K X Z := by
  refine tendsto_nhds_unique (derivative hk hx (sum_solid hy hz))
    (((derivative hk hx hy).add (derivative hk hx hz)).congr fun j => ?_)
  rw [add (sum_solid hk (solid_scaled hx (shrink_in j).1)) hy hz,add hk hy hz]
  ring

theorem mixed_scale (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) (hr : 0<r) :
    mixed K X (r • Y)=r*mixed K X Y := by
  refine tendsto_nhds_unique (derivative hk hx (solid_scaled hy hr))
    (((derivative hk hx hy).const_mul r).congr fun j => ?_)
  rw [(scale (sum_solid hk (solid_scaled hx (shrink_in j).1)) hy hr).1,(scale hk hy hr).1]
  ring

theorem twice (hx : PR.Solid X) : X+X=(2:ℝ) • X := by
  apply eq_support (sum_solid hx hx) (solid_scaled hx two_pos)
  intro p
  rw [sum_read hx hx,sup_scaled hx two_pos,two_mul]

theorem mixed_self (hk : PR.Solid K) (hx : PR.Solid X) : mixed K X X=quad K X := by
  rw [mixed,twice hx,(scale hk hx two_pos).2]
  ring

theorem polar (hk : PR.Solid K) (hx : PR.Solid X) (hy : PR.Solid Y) :
    quadratic K X Y=mixed K X X+mixed K Y Y-2*mixed K X Y := by
  have ha := sum_solid hk hx
  have hb := sum_solid hk hy
  have hh := sum_solid hx hy
  have hm : OQ.mid (K+X) (K+Y)=K+(1/2:ℝ) • (X+Y) := by
    apply eq_support (middle ha hb) (sum_solid hk (solid_scaled hh (by norm_num)))
    intro p
    rw [mid_read ha hb,sum_read hk hx,sum_read hk hy,
      sum_read hk (solid_scaled hh (by norm_num)),sup_scaled hh (by norm_num),sum_read hx hy]
    ring
  have he := (invariant hk hx hy ha hb (fun p => by
    rw [sum_read hk hx,sum_read hk hy];ring)).2
  rw [he,quadratic,hm,mixed_self hk hx,mixed_self hk hy,mixed]
  have hv := (scale hk hh (half_pos one_pos)).2
  unfold quad poly at hv ⊢
  linarith only [hv]

end Planar.BEM
