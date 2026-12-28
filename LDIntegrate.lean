import LDTruncate

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open Dimension ND Ref BP BL PR

variable {n : ℕ} {a s : ℝ} {f g : ℕ → Space n → ℝ}
    {δ : ℕ → ℝ} {A R : ℕ → ℝ → ℝ} {W : ℝ → ℝ}

theorem scaled_sum {p q w : ℕ → ℝ} {w₀ B : ℝ}
    (hp : Tendsto (fun j => p j - q j) atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 w₀))
    (hq : ∀ᶠ j in atTop, |q j| ≤ B) :
    Tendsto (fun j => w j * p j - w₀ * q j) atTop (𝓝 0) := by
  have ht : IsBoundedUnder (· ≤ ·) atTop (norm ∘ q) :=
    ⟨B,show ∀ᶠ j in atTop, ‖q j‖ ≤ B from by simpa [Real.norm_eq_abs] using hq⟩
  have hw' : Tendsto (fun j => w j - w₀) atTop (𝓝 0) := by
    simpa using hw.sub_const w₀
  have h := (hw.mul hp).add (hw'.zero_mul_isBoundedUnder_le ht)
  rw [mul_zero,add_zero] at h
  exact h.congr' (Eventually.of_forall fun j => by ring)

theorem tv_of_layers (ha : 0<a) (hf : ∀ j, Law s (f j)) (hg : ∀ j, Law s (g j))
    (hi : ∀ j, Integrable (A j)) (hw : Integrable W)
    (hr : ∀ j, Integrable (R j))
    (hs : Tendsto (fun j => ∫ y, R j y) atTop (𝓝 0))
    (he : ∀ j, ∀ᵐ y, |HI.gap a (f j) (g j) y/δ j-A j y| ≤ |W y|+R j y ∧ 0 ≤ R j y)
    (hp : ∀ᵐ y, Tendsto (fun j => HI.gap a (f j) (g j) y/δ j-A j y) atTop (𝓝 0)) :
    Tendsto (fun j => 2*tv (f j) (g j)/δ j - ∫ y, A j y) atTop (𝓝 0) := by
  have h (j : ℕ) : Integrable (fun y => HI.gap a (f j) (g j) y/δ j-A j y) :=
    ((HI.height_tv ha (hf j) (hg j)).1.div_const _).sub (hi j)
  have ht := dominated_extra h hw hr hs he hp
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  rw [integral_sub ((HI.height_tv ha (hf j) (hg j)).1.div_const _) (hi j),
    integral_div,(HI.height_tv ha (hf j) (hg j)).2]

end Planar.LD

