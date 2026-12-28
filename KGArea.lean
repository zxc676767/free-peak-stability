import KGBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KG
variable {A B : Set E} {a b t u v x y z r : ℝ}

/-- Length of the vertical section at an abscissa. -/
def length (A : Set E) (x : ℝ) := volume.real (Prod.mk x ⁻¹' A)

theorem area_fubini (ha : MeasurableSet A) (hf : volume A ≠ ∞) :
    Integrable (length A) ∧ (∫ x, length A x) = volume.real A := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff ha).mpr (integrableOn_const.mpr (Or.inr hf.lt_top))
  have he : (fun x => ∫ y, f (x,y)) = length A := by
    ext x
    have h (x : ℝ) : (fun y => f (x,y)) =
        (Prod.mk x ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
      ext y
      simp only [f,indicator,mem_preimage]
    have hm : MeasurableSet (Prod.mk x ⁻¹' A) := ha.preimage (by fun_prop)
    rw [h x,integral_indicator_const _ hm,
      smul_eq_mul,mul_one]
    rfl
  rw [← he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi]
  unfold f
  rw [integral_indicator_const _ ha,smul_eq_mul,mul_one]
  rfl

theorem in_range (hr : 0<r) (a t : ℝ) :
    a+r*t ∈ Icc a (a+r) ↔ t ∈ Icc (0:ℝ) 1 := by
  rw [mem_Icc,mem_Icc,le_add_iff_nonneg_right,add_le_add_iff_left,
    mul_nonneg_iff_of_pos_left hr]
  exact and_congr_right fun _ => ⟨(fun h => le_of_mul_le_mul_left (by rwa [mul_one]) hr),
    mul_le_of_le_one_right hr.le⟩

theorem area_on (ha : MeasurableSet A) (hf : volume A ≠ ∞)
    (hr : 0<r) (hl : ∀ p∈A, p.1∈Icc a (a+r)) :
    IntegrableOn (fun t => length A (a+r*t)) (Icc (0:ℝ) 1) ∧
    (∫ t in Icc (0:ℝ) 1, length A (a+r*t))*r = volume.real A := by
  obtain ⟨hi,he⟩ := area_fubini ha hf
  have h₁ : Integrable (fun t => length A (a+r*t)) :=
    (integrable_comp_mul_left_iff _ hr.ne').mpr (hi.comp_add_left a)
  have h₂ (t : ℝ) (ht : t ∉ Icc (0:ℝ) 1) : length A (a+r*t) = 0 := by
    have hz : Prod.mk (a+r*t) ⁻¹' A = ∅ := by
      refine Set.eq_empty_of_forall_not_mem ?_
      intro y hy
      exact ht ((in_range hr a t).mp (hl (a+r*t,y) hy))
    rw [length,hz,measureReal_empty]
  refine ⟨h₁.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  have hx := Measure.integral_comp_mul_left (fun x => length A (a+x)) r
  rw [hx,abs_of_pos (inv_pos.mpr hr),smul_eq_mul,integral_add_left_eq_self,
    he,mul_comm ((r:ℝ)⁻¹ * _),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

end Planar.KG
