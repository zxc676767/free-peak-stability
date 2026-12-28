import BEMEnd
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h w μ g : ι → ℝ}

omit [Fintype ι] in
theorem normalize (H : Fan K X l h w) (hz : 0∈interior K) :
    ∃ (v : ι → Dual (m+2)) (b : ι → ℝ), Fan K X v (fun _ => 1) b := by
  have hp (i : ι) : 0<h i := by
    obtain ⟨F⟩ := NN.frame_exists (H.nonzero i)
    simpa only [map_zero,(BEG.bounds H i).1] using BCN.strict H.left hz F.eq
  let v := fun i => (h i)⁻¹ • l i
  let b := fun i => w i/h i
  have he (i : ι) (x) : v i x=l i x/h i := by
    simp only [v,ContinuousLinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div]
  have hu (i : ι) (a t : ℝ) : a*1+t*b i=(a*h i+t*w i)/h i := by
    unfold b
    have := hp i
    field_simp
  refine ⟨v,b,H.left,H.right,?_,?_,fun i => smul_ne_zero (inv_ne_zero (hp i).ne') (H.nonzero i)⟩
  · intro a t ha ht hh
    rw [←H.combined a t ha ht hh]
    ext x
    apply forall_congr'
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hu,
      div_le_div_iff_of_pos_right (hp i)]
  intro t ht i
  obtain ⟨x,hx,hj⟩ := H.face t ht i
  refine ⟨x,?_,?_⟩
  · simp only [offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hu] at hx ⊢
    rw [hx]
  intro j hj'
  simp only [offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,hu,div_lt_div_iff_of_pos_right (hp j)]
  exact hj j hj'

end Planar.BEM
