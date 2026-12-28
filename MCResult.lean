import MCGradient
import MCInterior

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


variable {K : Set (Space n)} {A C : ℕ → Set (Space n)}
  {X Y : ℕ → Space n → Space n} {w : ℕ → Space n} {δ : ℕ → ℝ} {p : ℕ → ℕ}
  {v : Velocity n} {T : Fields n} {φ : Space n → ℝ}

/-- Identification of the limiting matrix on the interior of the
Hausdorff limit. This concerns the unmodified distributional derivative,
with the same sequence of velocities and columns as in compact_first_variation. -/
theorem interior_derivative (h : ∀ j, Transport (A j) (C j) (X j) (Y j))
    (hk : IsCompact K) (hne : K.Nonempty)
    (hd : Tendsto (fun j => hausdorffDist K (C (p j))) atTop (𝓝 0))
    (hv : ∀ z : Velocity n, Tendsto (fun j =>
      ∫ x in C (p j), ⟪scaled (X (p j)) (w (p j)) (δ (p j)) x,z x⟫)
      atTop (𝓝 (∫ x, ⟪v x,z x⟫)))
    (hT : ∀ Z : Fields n, Tendsto (fun j =>
      ∫ x in C (p j), ⟪cols (fderiv ℝ (scaled (X (p j)) (w (p j)) (δ (p j))) x),Z x⟫)
      atTop (𝓝 (∫ x, ⟪T x,Z x⟫)))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior K)
    (i : Fin n) (a : Space n) :
    (∫ x, ⟪T x i,a⟫*φ x) =
      -(∫ x, ⟪v x,a⟫*fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  have hi := interior_capture (U:=C ∘ p) hk hne (fun j => (h (p j)).c) hd hc hs
  exact weak_derivative (U:=C ∘ p)
    (F:=fun j => scaled (X (p j)) (w (p j)) (δ (p j)))
    (fun j => ⟨_,(h (p j)).scaled_lip _ _⟩) hv hT hφ hc hi i a

end Planar.LV

