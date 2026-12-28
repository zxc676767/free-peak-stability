import NJCauchyTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

abbrev Edge (n : ℕ) := Lp (Space n) 2 (σ n)

theorem lp_dist_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Lp (Space n) 2 μ) :
    dist f g ^ 2 = ∫ x, ‖f x - g x‖^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply,real_inner_self_eq_norm_sq]

theorem strong_of_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → Space n} (hi : ∀ᶠ j in atTop, MemLp (f j) 2 μ)
    (ht : Tendsto (fun q : ℕ × ℕ => ∫ x, ‖f q.1 x-f q.2 x‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ W : Lp (Space n) 2 μ, Tendsto (fun j => ∫ x, ‖f j x-W x‖^2 ∂μ) atTop (𝓝 0) := by
  let g (j) : Lp (Space n) 2 μ := if h : MemLp (f j) 2 μ then h.toLp _ else 0
  have he : ∀ᶠ j in atTop, g j =ᵐ[μ] f j := by
    filter_upwards [hi] with j hj
    unfold g
    rw [dif_pos hj]
    exact hj.coeFn_toLp
  have hm : Tendsto (fun q : ℕ × ℕ => dist (g q.1) (g q.2)^2) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [top1.eventually he,top2.eventually he] with q h₁ h₂
    rw [lp_dist_sq]
    apply integral_congr_ae
    filter_upwards [h₁,h₂] with x hx hy
    rw [hx,hy]
  have hc : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp
      (hm.eventually (gt_mem_nhds (by positivity : 0<ε^2)))
    exact ⟨N,fun i hi j hj => (sq_lt_sq₀ dist_nonneg hε.le).mp (hN i j hi hj)⟩
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete hc
  have hd : Tendsto (fun j => dist (g j) W ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.mp hW).pow 2)
  refine ⟨W,hd.congr' ?_⟩
  filter_upwards [he] with j hj
  rw [lp_dist_sq]
  apply integral_congr_ae
  filter_upwards [hj] with x hx
  rw [hx]

variable [Nontrivial (Space n)]

theorem Family.trace_limit (h : Family K U H V P D) (hz : z∈_root_.interior K) :
    ∃ W : Edge n, Tendsto (fun j =>
      ∫ ω, ‖trace (H j) (U j) z ω-W ω‖^2 ∂σ n) atTop (𝓝 0) := by
  refine strong_of_cauchy (f:=fun j => trace (H j) (U j) z) ?_ (h.trace_cauchy hz)
  filter_upwards [h.center hz] with j hj
  exact (trace_c (h.lip j).continuous (h.solid j) hj).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Planar.NJ

