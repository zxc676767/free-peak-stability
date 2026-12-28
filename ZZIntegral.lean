import XTWhole
import XTFatou
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZZ
open Ref XT
variable {n : ℕ} {s u v a b r y d k : ℝ}


variable {e q : ℕ → ℝ → ℝ} {W H : ℝ → ℝ}

theorem integrated (hi : ∀ᶠ j in atTop, Integrable (e j) ∧ Integrable (q j) ∧
      (∫ y, q j y)=0 ∧ ∀ y, |q j y| ≤ e j y)
    (hw : Integrable W) (hw' : (∫ y in Ioi 0, W y)=∫ y, W y)
    (hh : IntegrableOn H (Ioi 0))
    (he : Tendsto (fun j => ∫ y, e j y) atTop (𝓝 (∫ y, W y)))
    (ha : ∀ᵐ y ∂volume, 0<y → Tendsto (fun j => e j y) atTop (𝓝 (W y)))
    (ht : ∀ y>0, Tendsto (fun j => q j y) atTop (𝓝 (H y))) :
    (∫ y in Ioi 0, H y)≤0 := by
  let f := fun j => e j + q j
  let g := (Ioi (0:ℝ)).indicator (W+H)
  have hi' : ∀ᶠ j in atTop, Integrable (f j) := hi.mono (fun _ a => a.1.add a.2.1)
  have hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume, 0≤f j y := by
    filter_upwards [hi] with j hj
    filter_upwards with y
    change 0 ≤ e j y + q j y
    linarith only [(neg_le_abs _).trans (hj.2.2.2 y)]
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr
    (hw.integrableOn.add hh)
  have hb : ∀ᵐ y ∂volume, ∀ r : ℝ, r<g y → ∀ᶠ j in atTop, r≤f j y := by
    filter_upwards [ha] with y hy
    by_cases h : y∈Ioi (0:ℝ)
    · simp only [g,indicator_of_mem h,Pi.add_apply]
      intro r hr
      exact (((hy h).add (ht y h)).eventually_const_lt hr).mono fun _ hj => hj.le
    rw [show g y=0 from indicator_of_not_mem h _]
    intro r hr
    filter_upwards [hi] with j hj
    change r≤ e j y + q j y
    linarith only [hr,(neg_le_abs _).trans (hj.2.2.2 y)]
  have h₁ : Tendsto (fun j => ∫ y, f j y) atTop (𝓝 (∫ y, W y)) := by
    apply he.congr'
    filter_upwards [hi] with j hj
    simp only [f,Pi.add_apply,integral_add hj.1 hj.2.1,hj.2.2.1,add_zero]
  have h₂ : (∫ y, g y) ≤ ∫ y, W y := by
    apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    exact ge_of_tendsto h₁ (fatou hi' hp hg hb r hr)
  simp only [g,integral_indicator measurableSet_Ioi,Pi.add_apply,
    integral_add (hw.integrableOn (s:=Ioi 0)) hh,hw'] at h₂
  linarith only [h₂]

theorem cancel (hi : ∀ᶠ j in atTop, Integrable (e j) ∧ Integrable (q j) ∧
      (∫ y, q j y)=0 ∧ ∀ y, |q j y| ≤ e j y)
    (hw : Integrable W) (hw' : (∫ y in Ioi 0, W y)=∫ y, W y)
    (hh : IntegrableOn H (Ioi 0))
    (he : Tendsto (fun j => ∫ y, e j y) atTop (𝓝 (∫ y, W y)))
    (ha : ∀ᵐ y ∂volume, 0<y → Tendsto (fun j => e j y) atTop (𝓝 (W y)))
    (ht : ∀ y>0, Tendsto (fun j => q j y) atTop (𝓝 (H y))) :
    (∫ y in Ioi 0, H y)=0 := by
  refine le_antisymm (integrated hi hw hw' hh he ha ht) ?_
  have hv := integrated (q:=fun j => -q j) (H:=-H) (e:=e) (by
    filter_upwards [hi] with j hj
    refine ⟨hj.1,hj.2.1.neg,?_,fun y => ?_⟩
    · simp only [Pi.neg_apply,integral_neg,hj.2.2.1,neg_zero]
    simp only [Pi.neg_apply,abs_neg];exact hj.2.2.2 y)
    hw hw' hh.neg he ha (fun y hy => (ht y hy).neg)
  simpa only [Pi.neg_apply,integral_neg,neg_nonpos] using hv

end Planar.ZZ
