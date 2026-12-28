import ORTrial
import ORDiagonal
import ORGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OR
open Dimension ND NP NJ OQ
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V L : ℕ → Set (Space n)} {δ τ : ℕ → ℝ}
  {x y z : Space n} {p q : Dual n}
variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))}
  {E : ℝ} {f : Dir (m+2) → ℝ}

open ON
variable {k : ℕ} {ξ : Space (m+2)}

/-- Every recovered pair carries an actual common polyhedral fan. The
energy and trace statements hold jointly for any moving parameters,
including parameters tending to the ends of the open segment. -/
structure Recovery (X : Set (Space (m+2))) (ξ : Space (m+2)) (k : ℕ)
    (f : Dir (m+2) → ℝ) (E : ℝ) (δ : ℕ → ℝ) (R : ℕ → Trial m) : Prop where
  nearA : Near X (fun j => (R j).A)
  nearB : Near X (fun j => (R j).B)
  trace : ∀ τ : ℕ → ℝ, (∀ j, τ j∈Ioo (0:ℝ) 1) →
    Tendsto (fun j => error k (ON.segment (R j).A (R j).B (τ j))
      (R j).A (R j).B ξ (δ j) f) atTop (𝓝 0)
  ridge : ∀ τ : ℕ → ℝ, (∀ j, τ j∈Ioo (0:ℝ) 1) →
    Tendsto (fun j => (R j).G.energy (δ j) (τ j)) atTop (𝓝 E)

theorem recovery (hx : PR.Solid X) (hf : Good k f) (hE : Exact X ξ k f E)
    (hd : ∀ j, δ j∈Ioo (0:ℝ) 1) (h₀ : Tendsto δ atTop (𝓝 0)) :
    ∃ R, Recovery X ξ k f E δ R := by
  obtain ⟨e,he,he'⟩ := diagonal (fun j r => ∃ R, fits X ξ k f E r (δ j) R)
    (fun _ hr => recovery_stage hx hf hE hd h₀ hr)
  obtain ⟨R,hR⟩ := choose_eventual (fun j => fits X ξ k f E (e j) (δ j)) he'
  refine ⟨R,?_,?_,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => hausdorffDist_nonneg) (hR.mono fun _ hj => hj.1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => hausdorffDist_nonneg) (hR.mono fun _ hj => hj.2.1.le)
  · intro τ hτ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _))
      (hR.mono fun j hj => (hj.2.2 (τ j) (hτ j)).2.1.le)
  intro τ hτ
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  filter_upwards [hR,he.eventually_lt_const hr] with j hj hj'
  rw [Real.dist_eq,data_energy (R j).G _ (hτ j)]
  exact (hj.2.2 (τ j) (hτ j)).2.2.trans hj'

end Planar.OR
