import LPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Chain
variable (D : Chain μ)

theorem width_nn : 0 ≤ D.width := integral_nonneg_of_ae D.nn

theorem scores (p q : ℝ) :
    D.y q - p*D.x q = D.c + ∫ ω,
      (D.cut (fun v => D.τ v * D.m v) q ω - p * D.cut D.m q ω) ∂μ := by
  rw [integral_sub (D.cut_int D.moment q) ((D.cut_int D.mass q).const_mul p),
    integral_const_mul,← add_sub_assoc]
  rfl

theorem best (p q : ℝ) : D.y q - p*D.x q ≤ D.y p - p*D.x p := by
  rw [scores,scores]
  apply add_le_add_left
  apply integral_mono_ae ((D.cut_int D.moment q).sub ((D.cut_int D.mass q).const_mul p))
    ((D.cut_int D.moment p).sub ((D.cut_int D.mass p).const_mul p))
  filter_upwards [D.nn] with ω h
  simp only [Pi.sub_apply,cut_eval]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · linarith only [mul_le_mul_of_nonneg_right (not_lt.mp h₂) h]
  · linarith only [mul_le_mul_of_nonneg_right h₂.le h]
  · exact le_rfl

theorem y_pos : Tendsto (fun n : ℕ => D.y n) atTop (𝓝 D.c) := by
  simpa only [add_zero] using (D.tail_pos D.moment).const_add D.c

theorem y_neg : Tendsto (fun n : ℕ => D.y (-(n:ℝ))) atTop (𝓝 D.tip) :=
  (D.tail_neg D.moment).const_add D.c

theorem left_bound (p : ℝ) : D.c ≤ D.y p - p*D.x p := by
  have h := D.y_pos.sub ((D.tail_pos D.mass).const_mul p)
  rw [mul_zero,sub_zero] at h
  exact le_of_tendsto h (Eventually.of_forall (fun n => D.best p n))

theorem right_bound (p : ℝ) : D.tip - p*D.width ≤ D.y p - p*D.x p :=
  le_of_tendsto (D.y_neg.sub ((D.tail_neg D.mass).const_mul p))
    (Eventually.of_forall (fun n => D.best p (-(n:ℝ))))

theorem cross (G : Chain μ) (he : D.width = G.width)
    (hl : 0≤D.c+G.c) (hr : 0≤D.tip+G.tip) (q p : ℝ) :
    -D.y q - p*D.x q ≤ G.y p - p*G.x p := by
  rcases le_total 0 (p+q) with hp|hp
  · linarith only [D.left_bound q,G.left_bound p,hl,
      mul_nonneg hp (D.x_range q).1]
  have ht := G.right_bound p
  rw [← he] at ht
  linarith only [D.right_bound q,ht,hr,
    mul_le_mul_of_nonpos_left (D.x_range q).2 hp]
end Chain

end Planar.LP
