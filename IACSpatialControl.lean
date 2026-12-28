import IACUniform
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
variable {R : ℝ} {g : Space n → ℝ}

theorem spatial_control (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (ht : Tendsto d atTop (𝓝 0)) (hZ : Tendsto Z atTop (𝓝 x))
    (hc : Continuous D) (hgc : Continuous g) :
    ∃ R>0, ∃ A>0, ∀ᶠ j in atTop, 0∈interior (S j) ∧ d j*A<1/2 ∧
      S j ⊆ closedBall 0 (R/3) ∧
      ∀ p∈bodyPolar (S j), ∀ y∈closedBall 0 R, |D p*g (y-Z j)|≤A := by
  obtain ⟨r,hr,hb⟩ := PC.inner hk hi hs hS
  have h₀ : (0:Space n)∈interior (closedBall 0 r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)
  obtain ⟨M,hM⟩ := hk.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := 3*(|M|+1)
  have hR : 0<R := by unfold R; positivity
  have hu : ∀ᶠ j in atTop, S j ⊆ closedBall 0 (R/3) := by
    filter_upwards [Tendsto.eventually_lt_const zero_lt_one hS] with j hj
    intro y hy
    have hd := hausdorffEdist_ne_top_of_nonempty_of_bounded hk.nonempty (hs j).nonempty
      hk.compact.isBounded (hs j).compact.isBounded
    obtain ⟨w,hw,hwy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hj hd
    have hw' : ‖w‖≤M := hM w hw
    rw [mem_closedBall,dist_zero_right]
    have hv := dist_triangle y w 0
    rw [dist_zero_right,dist_zero_right,dist_comm y w] at hv
    unfold R
    linarith only [hw',hwy,hv,le_abs_self M]
  have hv := (bodyPolar_compact h₀).prod ((isCompact_closedBall (0:Space n) R).prod
    (isCompact_closedBall x 1))
  have hcont : Continuous (fun q : Dual n × Space n × Space n => D q.1*g (q.2.1-q.2.2)) :=
    (hc.comp continuous_fst).mul (hgc.comp (continuous_snd.fst.sub continuous_snd.snd))
  obtain ⟨N,hN⟩ := hv.exists_bound_of_continuousOn hcont.continuousOn
  let A := |N|+1
  have hl := ht.mul_const A
  rw [zero_mul] at hl
  refine ⟨R,hR,A,by unfold A; positivity,?_⟩
  filter_upwards [hb,hu,hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    Metric.tendsto_nhds.mp hZ _ zero_lt_one] with j hj hu' hj' hz
  refine ⟨hj.1,hj',hu',fun p hp y hy => ?_⟩
  rw [←Real.norm_eq_abs]
  have hz' : Z j∈closedBall x 1 := mem_closedBall.mpr hz.le
  exact (hN (p,y,Z j) ⟨fun _ hx => hp _ (hj.2 hx),hy,hz'⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Planar.IAC
