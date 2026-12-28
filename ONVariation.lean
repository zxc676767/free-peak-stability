import ONPath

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
omit [Fintype ι] in
theorem shifted (P : Polynomial ℝ) (t : ℝ) :
    (P.comp (Polynomial.C t+X)).coeff 1=P.derivative.eval t ∧
    2*(P.comp (Polynomial.C t+X)).coeff 2=P.derivative.derivative.eval t := by
  let Q := P.comp (Polynomial.C t+X)
  have he (T : Polynomial ℝ) :
      (T.comp (Polynomial.C t+X)).derivative=T.derivative.comp (Polynomial.C t+X) := by
    rw [derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul]
  have h₁ : Q.derivative.coeff 0=P.derivative.eval t := by
    rw [coeff_zero_eq_eval_zero,he,eval_comp,eval_add,eval_C,eval_X,add_zero]
  have h₂ : Q.derivative.derivative.coeff 0=P.derivative.derivative.eval t := by
    rw [coeff_zero_eq_eval_zero,he,he,eval_comp,eval_add,eval_C,eval_X,add_zero]
  rw [coeff_derivative] at h₁
  rw [coeff_derivative,coeff_derivative] at h₂
  norm_num at h₁ h₂
  exact ⟨h₁,by rw [mul_comm];exact h₂⟩

namespace Fan
variable (H : Fan U V D h w) (F : ∀ i, NN.Frame (D i))
  (hP : ∀ t∈Icc (0:ℝ) 1, P.eval t=volume.real (segment U V t))
include H hP

theorem variation (ht : t∈Ioo (0:ℝ) 1) :
    P.derivative.eval t=NN.linear F (offset h w t) (w-h) ∧
    P.derivative.derivative.eval t=NN.quadratic F (offset h w t) (w-h) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨p,hp⟩ := H.strict ht'
  have hq : NN.Local (fun u => volume.real (cell D (offset h w t+u • (w-h))))
      (P.comp (Polynomial.C t+X)) := by
    constructor
    · rw [eval_comp,eval_add,eval_C,eval_X,add_zero,hP _ ht',←H.path ht']
      simp
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (sub_pos.mpr ht.2))] with u hu hv
    have hr : t+u∈Icc (0:ℝ) 1 := ⟨(add_pos ht.1 hu).le,by
      change u<1-t at hv;linarith only [hv]⟩
    rw [eval_comp,eval_add,eval_C,eval_X,hP _ hr,←H.path hr,path_add]
  rw [←(shifted P t).1,←(shifted P t).2]
  exact NN.ridge_formula (H.solid ht').compact hp (H.face t ht) F hq

theorem energy (ht : t∈Ioo (0:ℝ) 1) :
    NN.energy F (offset h w t) (w-h) =
      (P.derivative.eval t/(((m+2:ℕ):ℝ)*P.eval t))^2 -
        P.derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)*P.eval t) := by
  obtain ⟨h₁,h₂⟩ := H.variation F hP ht
  have ht' := Ioo_subset_Icc_self ht
  rw [NN.energy,NN.mean,NN.mixed,h₁,h₂,hP t ht',H.path ht']

end Fan

end Planar.ON
