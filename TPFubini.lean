import TPLayer

/-! Layer formula for total variation. Horizontally ordered weighted
indicators give equality in the triangle inequality. At a fixed point,
the indicators are always ordered when the peaks match. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TD
open Ref CX BP ND Dimension BL
variable {n : ℕ} {s m t r a b u v : ℝ} {f g : Space n → ℝ}
variable {K : Set (Space n)} {z x y : Space n}

section Integral
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {u v : E → ℝ}

theorem abs_int (hu : Integrable u μ) (hv : Integrable v μ)
    (ho : u ≤ v ∨ v ≤ u) :
    (∫ x, |u x - v x| ∂μ) = |(∫ x, u x ∂μ) - ∫ x, v x ∂μ| := by
  rcases ho with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (integral_mono hu hv h)),
      ← integral_sub hv hu]
    exact integral_congr_ae (Eventually.of_forall fun x => (abs_sub_comm _ _).trans
      (abs_of_nonneg (sub_nonneg.mpr (h x))))
  rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono hv hu h)),← integral_sub hu hv]
  exact integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (sub_nonneg.mpr (h x)))

end Integral

def gap (f g : Space n → ℝ) (t : ℝ) := ∫ x, |strip f (t,x)-strip g (t,x)|

theorem vertical_gap (hf : Law s f) (hg : Law s g) (he : M f = M g) (x : Space n) :
    (∫ t in Ioi (0:ℝ), |strip f (t,x) - strip g (t,x)|) = |f x - g x| := by
  obtain ⟨hi,hv⟩ := strip_vertical hf x
  obtain ⟨hj,hw⟩ := strip_vertical hg x
  refine (abs_int hi hj ?_).trans (by rw [hv,hw])
  rcases le_total (f x) (g x) with h|h
  · exact Or.inl fun _ => strip_mono hf he (fun hx => by change M g * _ ≤ _; rw [← he]; exact le_trans hx h)
  exact Or.inr fun _ => strip_mono hg he.symm (fun hx => by change M f * _ ≤ _; rw [he]; exact le_trans hx h)

theorem layer_tv (hf : Law s f) (hg : Law s g) (he : M f = M g) :
    IntegrableOn (gap f g) (Ioi 0) ∧ tv f g = (1/2) * ∫ t in Ioi (0:ℝ), gap f g t := by
  have hp : Integrable (fun p => |strip f p - strip g p|)
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := ((strip_prod hf).sub (strip_prod hg)).abs
  refine ⟨hp.integral_prod_left,?_⟩
  unfold tv gap
  rw [← integral_prod _ hp,integral_prod_symm _ hp]
  simp only [vertical_gap hf hg he]
  ring

theorem gap_lower (hf : Law s f) (hg : Law s g) (t : ℝ) :
    |p (sampling f) (information f) t - p (sampling g) (information g) t| ≤ gap f g t := by
  obtain ⟨hi,hv⟩ := strip_horizontal hf t
  obtain ⟨hj,hw⟩ := strip_horizontal hg t
  rw [← hv,← hw,← integral_sub hi hj]
  exact abs_integral_le_integral_abs

theorem gap_exact (hf : Law s f) (hg : Law s g) (he : M f = M g)
    (ho : level f t ⊆ level g t ∨ level g t ⊆ level f t) :
    gap f g t = |p (sampling f) (information f) t - p (sampling g) (information g) t| := by
  obtain ⟨hi,hv⟩ := strip_horizontal hf t
  obtain ⟨hj,hw⟩ := strip_horizontal hg t
  refine (abs_int hi hj ?_).trans (by rw [hv,hw])
  rcases ho with h|h
  · exact Or.inl fun _ => strip_mono hf he (@h _)
  exact Or.inr fun _ => strip_mono hg he.symm (@h _)

end Planar.TD
