import ORRecovery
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

variable {R : ℕ → Trial m}

theorem factor_pos (m : ℕ) (ht : t∈Ioo (0:ℝ) 1) : 0<factor m t :=
  mul_pos (mul_pos (by positivity) ht.1) (sub_pos.mpr ht.2)

theorem Recovery.energy_limit (h : Recovery X ξ k f E δ R)
    (ht : ∀ j, τ j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => OQ.energy (R j).A (R j).B (δ j) (τ j)) atTop (𝓝 E) := by
  simpa only [fun j => data_energy (R j).G (δ j) (ht j)] using h.ridge τ ht

/-- Uniform projective chord recovery, even when interpolation points
approach either endpoint. -/
theorem Recovery.gap_limit (h : Recovery X ξ k f E δ R)
    (hx : PR.Solid X) (hu : volume.real X=1) (hd : ∀ j, 0<δ j)
    (ht : ∀ j, τ j∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => gap (R j).A (R j).B (δ j) (τ j)/factor m (τ j)) atTop (𝓝 E) := by
  have h₁ := fun j => (R j).G.H.left
  have h₂ := fun j => (R j).G.H.right
  choose r hr he using fun j => gap_exact (h₁ j) (h₂ j) (hd j) (ht j)
  have hs := size_limit hx h₁ h₂ h.nearA h.nearB hr
  rw [hu,Real.one_rpow] at hs
  have hi := hs.mul (h.energy_limit hr)
  rw [one_mul] at hi
  refine hi.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [he j,mul_div_cancel_left₀ _ (factor_pos m (ht j)).ne']

theorem Recovery.gap_at (h : Recovery X ξ k f E δ R)
    (hx : PR.Solid X) (hu : volume.real X=1) (hd : ∀ j, 0<δ j)
    (ht : t∈Ioo (0:ℝ) 1) :
    Tendsto (fun j => gap (R j).A (R j).B (δ j) t) atTop (𝓝 (factor m t*E)) := by
  have hh := (h.gap_limit hx hu hd (fun _ => ht)).const_mul (factor m t)
  simpa only [mul_div_cancel₀ _ (factor_pos m ht).ne'] using hh

end Planar.OR
