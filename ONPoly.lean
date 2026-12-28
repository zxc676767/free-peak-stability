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
def Bernstein (n : ℕ) (P : Polynomial ℝ) :=
  ∑ i∈Finset.range (n+1), Polynomial.C (P.coeff i)*X^i*(1-X)^(n-i)

theorem degree (P : Polynomial ℝ) (n : ℕ) : (Bernstein n P).natDegree≤n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hu : (1-(X:Polynomial ℝ)).natDegree≤1 := (natDegree_sub_le ..).trans (by simp)
  have hv : ((1-(X:Polynomial ℝ))^(n-i)).natDegree≤n-i :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hu).trans_eq (Nat.mul_one _))
  have he : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le ..).trans ?_) hv).trans_eq
    (Nat.add_sub_of_le he))
  simp

namespace Fan
variable [Finite ι] (H : Fan A B L h w)
include H

theorem inside :
    ∃ Q : Polynomial ℝ, Q.natDegree≤n ∧ ∀ t∈Ioo (0:ℝ) 1,
      Q.eval t=volume.real (cell L (offset h w t)) := by
  have ha := H.left.compact
  have hb := H.right.compact
  rw [←H.endpoints.1] at ha
  rw [←H.endpoints.2] at hb
  obtain ⟨P,hd,hP⟩ := polynomial n L h w ha hb H.fits
  dsimp only at hP
  refine ⟨Bernstein n P,degree P n,?_⟩
  intro t ht
  have h₁ := sub_pos.mpr ht.2
  rw [offset,scaled _ _ _ h₁,smul_volume _ h₁.le,← hP _ (div_pos ht.1 h₁),reverse_sum hd h₁]
  simp only [Bernstein,eval_finset_sum,eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_one]

theorem extend {Q : Polynomial ℝ} (hq : ∀ t∈Ioo (0:ℝ) 1,
      Q.eval t=volume.real (cell L (offset h w t))) (ht : t∈Icc (0:ℝ) 1) :
    Q.eval t=volume.real (cell L (offset h w t)) := by
  obtain ⟨p,hp⟩ := H.strict ht
  let c := 1/2-t
  have hu : Tendsto (fun u : ℝ => Q.eval (t+u*c)) (𝓝[>] 0) (𝓝 (Q.eval t)) := by
    simpa using (show Continuous (fun u : ℝ => Q.eval (t+u*c)) from
      Q.continuous.comp (by fun_prop)).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  refine tendsto_nhds_unique hu ((NN.perturb (H.solid ht).compact hp (c • (w-h))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with u hu hv
  change 0<u at hu
  change u<1 at hv
  have ha : t+u*c∈Ioo (0:ℝ) 1 := by
    unfold c
    constructor <;> nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hv.le) ht.1,
      mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr ht.2)]
  rw [hq _ ha,path_add,smul_smul]

theorem polynomial_path :
    ∃ Q : Polynomial ℝ, Q.natDegree≤n ∧ ∀ t∈Icc (0:ℝ) 1,
      Q.eval t=volume.real (segment A B t) := by
  obtain ⟨Q,hq,hQ⟩ := H.inside
  exact ⟨Q,hq,fun t ht => (H.extend hQ ht).trans (congrArg volume.real (H.path ht))⟩

end Fan

end Planar.ON
