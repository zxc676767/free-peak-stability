import OQDecompose
import OUVolume
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEF
open Dimension NP NJ OQ
variable {n : ℕ} {l : Dual (n+1)} {A B : Set (Space (n+1))}
  {X Y : Set (Space n)} {t : ℝ}

def pad (X : Set (Space n)) (j : ℕ) := X+closedBall 0 (1/((j:ℝ)+1))

theorem pad_solid (hx : Summand X) (j : ℕ) : PR.Solid (pad X j) := by
  have hr : 0<1/((j:ℝ)+1) := by positivity
  have hv := Measure.measure_pos_of_mem_nhds (volume : Measure (Space n))
    (closedBall_mem_nhds (x:=(0:Space n)) hr)
  exact (hx.enlarge ⟨isCompact_closedBall _ _,convex_closedBall _ _,
    ENNReal.toReal_pos hv.ne' (isCompact_closedBall _ _).measure_lt_top.ne⟩).1

theorem pad_dist (X Y : Set (Space n)) (j : ℕ) (ht : 0≤t) :
    hausdorffDist (X+t • Y) (pad X j+t • pad Y j) ≤ (1+t)*(1/((j:ℝ)+1)) := by
  let r := 1/((j:ℝ)+1)
  have hr : 0<r := by unfold r; positivity
  refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨x+t • y,⟨x,⟨x,hx,0,mem_closedBall_self hr.le,add_zero _⟩,
      _,⟨y,⟨y,hy,0,mem_closedBall_self hr.le,add_zero _⟩,rfl⟩,rfl⟩,?_⟩
    rw [dist_self]
    positivity
  rintro _ ⟨_,⟨x,hx,u,hu,rfl⟩,_,⟨_,⟨y,hy,v,hv,rfl⟩,rfl⟩,rfl⟩
  refine ⟨x+t • y,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,?_⟩
  rw [mem_closedBall,dist_zero_right] at hu hv
  dsimp only
  rw [smul_add,add_add_add_comm,dist_eq_norm,add_sub_cancel_left,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add hu (by
    rw [norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hv ht))

theorem sum_solid (hx : PR.Solid X) (hy : PR.Solid Y) (ht : 0≤t) :
    PR.Solid (X+t • Y) := by
  rcases ht.eq_or_lt with rfl|h
  · rw [Set.zero_smul_set hy.nonempty,add_zero]
    exact hx
  simpa using ON.solid_mix hx hy 1 h

theorem pad_volume (hx : Summand X) (hy : Summand Y) (ht : 0≤t) :
    Tendsto (fun j => volume.real (pad X j+t • pad Y j)) atTop (𝓝 (volume.real (X+t • Y))) := by
  have hc := hx.compact.add (hy.compact.smul t)
  have he : (X+t • Y).Nonempty := hx.nonempty.add hy.nonempty.smul_set
  have hs (j) := sum_solid (pad_solid hx j) (pad_solid hy j) ht
  have h : Tendsto (fun j => hausdorffDist (X+t • Y) (pad X j+t • pad Y j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => hausdorffDist_nonneg) (fun j => pad_dist X Y j ht) ?_
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1+t)
  obtain ⟨M,hM⟩ := h.bddAbove_range
  refine MD.volume_limit hc he hs h (hc.cthickening (r:=M+1)) ?_
  intro j x hxx
  have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded he (hs j).nonempty
    hc.isBounded (hs j).compact.isBounded
  obtain ⟨y,hh',hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hxx
    (lt_add_of_le_of_pos (hM (mem_range_self j)) zero_lt_one) hh
  exact mem_cthickening_of_dist_le _ _ _ _ hh' (by rw [dist_comm]; exact hd.le)

end Planar.BEF
