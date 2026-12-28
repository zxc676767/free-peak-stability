import IACCut
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}
open KY
variable {A : ℝ} {D : Dual n → ℝ}

theorem cut_near (hk : PR.Solid K) (hs : ∀ j, PR.Solid (S j))
    (hz : ∀ j, 0∈interior (S j)) (hS : Near K S) (hd : ∀ j, 0<d j)
    (ht : Tendsto d atTop (𝓝 0)) (ha : 0<A) (hsmall : ∀ j, d j*A<1/2)
    (hb : ∀ j, ∀ p∈bodyPolar (S j), |D p|≤A) :
    Near K (fun j => cut (S j) (d j) D) := by
  have hl (j) : 0<1-d j*A := by linarith only [hsmall j]
  have hu (j) : 0<1+2*(d j*A) := by have := hd j; positivity
  have hl' : Tendsto (fun j => 1-d j*A) atTop (𝓝 1) := by
    simpa using (ht.mul_const A).const_sub 1
  have hu' : Tendsto (fun j => 1+2*(d j*A)) atTop (𝓝 1) := by
    simpa using ((ht.mul_const A).const_mul 2).const_add 1
  have hl'' := QB.shell_near hk hS hs hl hl' (tendsto_const_nhds (x:=(0:Space n)))
  have hu'' := QB.shell_near hk hS hs hu hu' (tendsto_const_nhds (x:=(0:Space n)))
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  filter_upwards [Tendsto.eventually_lt_const (half_pos he) hl'',
    Tendsto.eventually_lt_const (half_pos he) hu''] with j hj hj'
  have hn (r : ℝ) (hr : 0<r) :=
    hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty
      (QB.shell_body (hs j) hr 0).nonempty hk.compact.isBounded
      (QB.shell_body (hs j) hr 0).compact.isBounded
  obtain ⟨h₁,h₂⟩ := sandwich (hs j) (hz j) (hd j) ha (hsmall j) (hb j)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_) (half_lt_self he)
  · intro y hy
    obtain ⟨z,hz',hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hj (hn _ (hl j))
    obtain ⟨w,hw,rfl⟩ := hz'
    exact ⟨_,h₁ ⟨w,hw,(zero_add _).symm⟩,hxz.le⟩
  intro y hy
  obtain ⟨w,hw,rfl⟩ := h₂ hy
  obtain ⟨z,hz',hxz⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (show _∈shell (S j) 0 (1+2*(d j*A)) from ⟨w,hw,zero_add _⟩) hj' (hn _ (hu j))
  exact ⟨_,hz',by rw [dist_comm]; exact hxz.le⟩

end Planar.IAC
