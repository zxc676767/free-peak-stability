import JHAbsolute

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem abs_first : (∫ x, |x| ∂QE.normal) = α := by
  have he := abs_formula 1
  simp only [pow_one,TG.tail,TG.G_zero,mul_one] at he
  rw [QE.normal_int,he,α_eq]

theorem abs_third : (∫ x, |x|^3 ∂QE.normal) = 2*α := by
  rw [QE.normal_int,abs_formula,cube_tail,α_eq,mul_div_assoc]

theorem half_first : (∫ x, x ∂half) = -α := by
  rw [half,integral_map (by fun_prop) (measurable_id'.aestronglyMeasurable),integral_neg,abs_first]

theorem half_second : (∫ x, x^2 ∂half) = 1 := by
  rw [half,integral_map (by fun_prop) ((measurable_id'.pow_const _).aestronglyMeasurable)]
  simp only [neg_sq,sq_abs,QE.normal_second]

theorem half_third : (∫ x, x^3 ∂half) = -(2*α) := by
  rw [half,integral_map (by fun_prop) ((measurable_id'.pow_const _).aestronglyMeasurable)]
  simp only [show ∀ x : ℝ, (-x)^3 = -(x^3) by intro x;ring,integral_neg,abs_third]

theorem half_moments :
    Moments half (fun x => x+α) (1-2/Real.pi) (-α*(4/Real.pi-1)) := by
  have h1 : Integrable (fun x => x) half := by simpa using half_int 1
  have h2 := half_int 2
  have h3 := half_int 3
  have m2 := h1.const_mul (2*α)
  have m3 := h2.const_mul (3*α)
  have n3 := h1.const_mul (3*α^2)
  have e2 : (fun x => (x+α)^2) = fun x => x^2 + 2*α*x + α^2 := by ext;ring
  have e3 : (fun x => (x+α)^3) = fun x => x^3 + 3*α*x^2 + 3*α^2*x + α^3 := by ext;ring
  refine ⟨by fun_prop,h1.add (integrable_const _),?_,?_,?_,?_,?_⟩
  · rw [e2];exact (h2.add m2).add (integrable_const _)
  · rw [e3];exact ((h3.add m3).add n3).add (integrable_const _)
  · rw [integral_add h1 (integrable_const _),half_first,integral_const,
      measureReal_univ_eq_one,one_smul,neg_add_cancel]
  · erw [e2,integral_add (h2.add m2) (integrable_const _),integral_add h2 m2,integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul,half_first,half_second,← α_sq]
    ring
  erw [e3,integral_add ((h3.add m3).add n3) (integrable_const _),integral_add (h3.add m3) n3,
    integral_add h3 m3,integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,
    one_smul,half_third,half_second,half_first,show 4/Real.pi = 2*α^2 by rw [α_sq];ring]
  ring

end Planar.JH
