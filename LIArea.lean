import LIBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LI

variable {n : ℕ} {A B : Set (E n)} {x y : Z n} {a b t u v z : ℝ}

def length (A : Set (E n)) (x : Z n) := volume.real (Prod.mk x ⁻¹' A)

theorem area_fubini (ha : MeasurableSet A) (hf : volume A ≠ ∞) :
    Integrable (length A) ∧ (∫ x, length A x) = volume.real A := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f ((volume : Measure (Z n)).prod volume) :=
    (integrable_indicator_iff ha).mpr (integrableOn_const.mpr (Or.inr hf.lt_top))
  have he : (fun x => ∫ y, f (x,y)) = length A := by
    ext x
    have h (x : Z n) : (fun y => f (x,y)) =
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


theorem area_on {D : Set (E n)} (hd : MeasurableSet D) (hs : D⊆A) (ha : IsCompact A) :
    IntegrableOn (length D) (base A) ∧ (∫ x in base A, length D x) = volume.real D := by
  obtain ⟨hi,he⟩ := area_fubini hd (measure_ne_top_of_subset hs ha.measure_lt_top.ne)
  have hz (x : Z n) (hx : x ∉ base A) : length D x = 0 := by
    have h : Prod.mk x ⁻¹' D = ∅ := by
      refine Set.eq_empty_of_forall_not_mem ?_
      intro y hy
      exact hx ⟨(x,y),hs hy,rfl⟩
    rw [length,h,measureReal_empty]
  exact ⟨hi.integrableOn,(setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans he⟩

theorem area (ha : IsCompact A) (ca : Convex ℝ A) :
    (∫ x in base A, hi A x+lo A x) = volume.real A := by
  rw [← (area_on ha.measurableSet (Subset.refl A) ha).2]
  refine setIntegral_congr_fun (base_compact ha).measurableSet ?_
  intro x hx
  have he : Prod.mk x ⁻¹' A = Icc (-lo A x) (hi A x) := Set.ext (slice ha ca hx)
  rw [length,he,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (edge ha hx)),sub_neg_eq_add]

end Planar.LI
