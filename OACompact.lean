import OADiagonal
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OA
open Dimension KG LP
variable {A B : Set E} {a b : ℝ}

theorem compact {M : ℝ} {f : ℕ → E → ℝ} (hm : 0<M) (hf : ∀ j, Regular M (f j)) :
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ Continuous u ∧ Regular M u ∧
      ∀ l : ℕ → ℕ, StrictMono l → ∀ (x : ℕ → E) (y : E), Tendsto x atTop (𝓝 y) →
      Tendsto (fun j => f (φ (l j)) (x j)) atTop (𝓝 (u y)) := by
  obtain ⟨φ,u,hφ,hu⟩ := diagonal hm hf
  have hr : Regular M u := by
    refine ⟨tendsto_nhds_unique (hu 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall (fun j => (hf (φ j)).1.symm))),?_⟩
    intro R hR x y hx hy
    exact le_of_tendsto (((hu x).sub (hu y)).pow 2)
      (Eventually.of_forall fun j => (hf (φ j)).2 R hR x y hx hy)
  refine ⟨φ,u,hφ,?_,hr,?_⟩
  · rw [Metric.continuous_iff]
    intro x ε he
    obtain ⟨d,hd,h⟩ := uniform_at (f:=fun _ => u) hm (fun _ => hr) x he
    exact ⟨d,hd,fun y hy => by rw [dist_comm];exact h y (by rwa [dist_comm]) 0⟩
  intro l hl x y hx
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨d,hd,h⟩ := uniform_at hm hf y (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp hx d hd,Metric.tendsto_nhds.mp ((hu y).comp hl.tendsto_atTop) _ (half_pos he)]
    with j hj hk
  have hl := h (x j) (by rwa [dist_comm]) (φ (l j))
  rw [dist_comm] at hl
  exact (dist_triangle _ (f (φ (l j)) y) _).trans_lt
    ((add_lt_add hl hk).trans_eq (add_halves ε))

end Planar.OA
