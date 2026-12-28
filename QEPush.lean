import QPMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QE
variable {n : ℕ} {a b x y z t u v c L : ℝ}


variable {X : Type} [MeasureSpace X] {μ : Measure X} {U : X → ℝ}

theorem scale_moments (h : QP.Moments μ U u v) (r : ℝ) :
    QP.Moments μ (fun x => r*U x) (r^2*u) (r^3*v) := by
  refine ⟨measurable_const.mul h.meas,h.one.const_mul _,?_,?_,?_,?_,?_⟩
  · simp only [mul_pow]
    exact h.two.const_mul _
  · simp only [mul_pow]
    exact h.three.const_mul _
  · rw [integral_const_mul,h.mean,mul_zero]
  · simp only [mul_pow,integral_const_mul,h.variance]
  simp only [mul_pow,integral_const_mul,h.third]

theorem push_moments (h : QP.Moments μ U u v) :
    QP.Moments (μ.map U) (fun x => x) u v := by
  have hm : AEMeasurable U μ := h.meas.aemeasurable
  have hi : Measurable (fun x : ℝ => x) := measurable_id
  refine ⟨hi,?_,?_,?_,?_,?_,?_⟩
  · exact (integrable_map_measure hi.aestronglyMeasurable hm).mpr h.one
  · exact (integrable_map_measure (hi.pow_const 2).aestronglyMeasurable hm).mpr h.two
  · exact (integrable_map_measure (hi.pow_const 3).aestronglyMeasurable hm).mpr h.three
  · rw [integral_map hm hi.aestronglyMeasurable]
    exact h.mean
  · rw [integral_map hm (hi.pow_const 2).aestronglyMeasurable]
    exact h.variance
  rw [integral_map hm (hi.pow_const 3).aestronglyMeasurable]
  exact h.third

end Planar.QE
