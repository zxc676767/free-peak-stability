import PXFrame

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}

def chord (f : ℝ → ℝ) (t : ℝ) := (1-t)*f 0+t*f 1

theorem chord_cont (f : ℝ → ℝ) : Continuous (chord f) := by unfold chord;fun_prop

theorem chord_bound {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (ht : t∈Icc (0:ℝ) 1) : chord f t ≤ f t := by
  simpa only [chord,smul_eq_mul,mul_zero,mul_one,zero_add] using
    hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem chord_integral (f : ℝ → ℝ) :
    (∫ t in Icc (0:ℝ) 1, chord f t) = (f 0+f 1)/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x => f 0*x+(f 1-f 0)*x^2/2) (chord f t) t := by
    convert ((hasDerivAt_id' t).const_mul (f 0)).add
      ((((hasDerivAt_id' t).pow 2).const_mul (f 1-f 0)).div_const 2) using 1
    unfold chord
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((chord_cont f).intervalIntegrable _ _)]
  ring

theorem concave_lower {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hi : IntegrableOn f (Icc 0 1)) :
    (f 0+f 1)/2 ≤ ∫ t in Icc (0:ℝ) 1, f t := by
  rw [← chord_integral]
  exact setIntegral_mono_on ((chord_cont f).integrableOn_Icc) hi measurableSet_Icc
    (fun _ h => chord_bound hf h)

theorem concave_eq {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hi : IntegrableOn f (Icc 0 1)) (he : (f 0+f 1)/2 = ∫ t in Icc (0:ℝ) 1, f t) :
    EqOn f (chord f) (Icc 0 1) := by
  have hc : ContinuousOn f (Ioo (0:ℝ) 1) := by
    simpa only [interior_Icc] using hf.continuousOn_interior
  have hi' : IntegrableOn (chord f) (Icc (0:ℝ) 1) := (chord_cont f).integrableOn_Icc
  have ha : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), 0 ≤ f t-chord f t :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ h => sub_nonneg.mpr (chord_bound hf h)
  have hz : ∫ t in Icc (0:ℝ) 1, f t-chord f t = 0 := by
    rw [integral_sub hi hi',chord_integral,he,sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae ha (hi.sub hi')).mp hz
  intro t ht
  rcases ht.1.eq_or_lt with h|hl
  · simp [← h,chord]
  rcases ht.2.eq_or_lt with h|hu
  · simp [h,chord]
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq
    (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae) isOpen_Ioo
      (hc.sub (chord_cont f).continuousOn) continuousOn_const ⟨hl,hu⟩)

end Planar.PX
