import NJTrace
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable [Nontrivial (Space n)]

/-- Cauchy estimate on the actual moving radial endpoints. -/
theorem Family.trace_cauchy (h : Family K U H V P D) (hz : z∈_root_.interior K) :
    Tendsto (fun q : ℕ × ℕ =>
      ∫ ω, ‖trace (H q.1) (U q.1) z ω-trace (H q.2) (U q.2) z ω‖^2 ∂σ n)
      atTop (𝓝 0) := by
  obtain ⟨m,hm,hl⟩ := radius_lower h.body hz
  rw [Metric.tendsto_nhds]
  intro ε he
  let e := coeff n m
  have hp : 0<e := coeff_pos n hm
  have ht : Tendsto (fun t : ℝ => 18*e*D*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => 18*e*D*t) by fun_prop).continuousWithinAt
      (s:=Ioi 0) (x:=0) |>.tendsto
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ t<m/2 ∧ 18*e*D*t<ε/2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hm)),
      ht.eventually (gt_mem_nhds (half_pos he))] with t ht h₁ h₂
    exact ⟨ht,h₁,h₂⟩
  obtain ⟨τ,hτ,hτ',he'⟩ := hu.exists
  have hl' (ω) : m ≤ radius K z ω - 2*τ := by linarith only [hτ',hl ω]
  obtain ⟨S,hs,hn,hi,hs'⟩ := shell_exists h.body hz hτ (fun ω => hm.le.trans (hl' ω))
  have hi' := (h.interior hs hn hi).const_mul (3*e/τ)
  rw [mul_zero] at hi'
  have hj := (h.center hz).and (h.radii hz hτ)
  filter_upwards [top1.eventually hj,top2.eventually hj,
    hi'.eventually (gt_mem_nhds (half_pos he))] with q hq hq' hε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hu' := shell_estimate (h.solid q.1).compact (h.solid q.2).compact hs
    (h.lip q.1) (h.lip q.2) hm hτ hl' hq.2 hq'.2
    (ray_mem (h.solid q.1) hq.1) (ray_mem (h.solid q.2) hq'.1) hs'
    (h.bd q.1) (h.bd q.2)
  exact hu'.trans_lt ((add_lt_add he' hε).trans_eq (add_halves _))

end Planar.NJ

