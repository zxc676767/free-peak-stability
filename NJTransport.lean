import NJPoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

variable {A : ℕ → Set (Space n)} {X Y : ℕ → Space n → Space n} {δ : ℕ → ℝ}

theorem field_bound (h : ∀ j, Transport (A j) (U j) (X j) (Y j))
    (w : ℕ → Space n) (hp : ∀ j, 0 < δ j)
    (he : ∀ j, volume.real (U j) - 1 ≤ D*(δ j)^2) (j : ℕ) :
    (∫ x in U j, energy (scaled (X j) (w j) (δ j)) x) ≤ 2*D := by
  have ha : energy (scaled (X j) (w j) (δ j)) =ᵐ[volume.restrict (U j)]
      (fun x => ((δ j)⁻¹)^2 * (LR.gap (X j) x)^2) := by
    filter_upwards [ae_restrict_of_ae (s:=U j)
      (((h j).lip (w j)).ae_differentiableAt (μ:=volume)),
      ae_restrict_of_ae (s:=U j) ((h j).derivative (w j))] with x hx hx'
    unfold energy scaled
    rw [fderiv_const_smul hx]
    erw [norm_smul ((δ j)⁻¹ : ℝ) (fderiv ℝ (disp (X j) (w j)) x),Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp j)),mul_pow,hx']
  rw [integral_congr_ae ha,integral_const_mul]
  exact scaled_square (hp j) (h j).square.2 (by norm_num) (he j)

theorem transport_family (h : ∀ j, Transport (A j) (U j) (X j) (Y j))
    (w : ℕ → Space n) (hp : ∀ j, 0 < δ j) (hD : 0<D)
    (he : ∀ j, volume.real (U j) - 1 ≤ D*(δ j)^2)
    (hK : PR.Solid K) (hd : Tendsto (fun j => hausdorffDist K (U j)) atTop (𝓝 0))
    (hv : ∀ Z : Velocity n, Tendsto (fun j =>
      ∫ x in U j, ⟪scaled (X j) (w j) (δ j) x,Z x⟫)
      atTop (𝓝 (∫ x, ⟪V x,Z x⟫))) :
    Family K U (fun j => scaled (X j) (w j) (δ j)) V
      (fun j => ‖(δ j)⁻¹‖₊ * (2+1+0)) (2*D) :=
  ⟨hK,fun j => (h j).c,hd,fun j => (h j).scaled_lip _ _,field_bound h w hp he,by positivity,hv⟩

end Planar.NJ

