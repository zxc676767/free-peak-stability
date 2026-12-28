import ONControl

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

open Polynomial
variable [Fintype ι] {m : ℕ} {D : ι → Space (m+2) →L[ℝ] ℝ}
  {U V : Set (Space (m+2))} {P : Polynomial ℝ}
theorem mean_normalize {D : ι → Space (m+2) →L[ℝ] ℝ}
    (F : ∀ i, NN.Frame (D i)) (b d : ι → ℝ) (r : ℝ) :
    NN.mean F b (r • d)=r*NN.mean F b d :=
  map_smul (NN.meanMap F b) r d

theorem energy_normalize (F : ∀ i, NN.Frame (D i)) (b d : ι → ℝ) (δ : ℝ) :
    NN.energy F b (δ⁻¹ • d)=NN.energy F b d/δ^2 := by
  rw [NN.energy,NN.energy,mean_normalize,←NN.pair_diag,←NN.pair_diag,
    div_eq_mul_inv]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_pow,inv_pow]
  ring

namespace Fan
variable (H : Fan U V D h w) (F : ∀ i, NN.Frame (D i))
  (hP : ∀ t∈Icc (0:ℝ) 1, P.eval t=volume.real (segment U V t))
include H hP

theorem normalized (ht : t∈Ioo (0:ℝ) 1) (δ : ℝ) :
    NN.mean F (offset h w t) (δ⁻¹ • (w-h))=logSlope m P t/δ ∧
    NN.energy F (offset h w t) (δ⁻¹ • (w-h))=curvature m P t/δ^2 := by
  refine ⟨?_,?_⟩
  · have ht' := Ioo_subset_Icc_self ht
    rw [mean_normalize,NN.mean,H.path ht',←hP t ht',←(H.variation F hP ht).1,
      inv_mul_eq_div,logSlope]
  rw [energy_normalize,H.energy F hP ht]
  rfl
end Fan

end Planar.ON
