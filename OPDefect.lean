import OPMin
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.OP

theorem defect_limit {U : Set ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {b : ℝ} {p : ℕ → ℝ}
    (hU : MeasurableSet U) (hG : IntegrableOn G U)
    (hp : ∀ y∈U, 0≤G y)
    (hF : ∀ᶠ j in atTop, IntegrableOn (F j) U ∧ ∀ y∈U, 0≤F j y)
    (he : ∀ y∈U, ∀ a<G y, ∀ᶠ j in atTop, a<F j y)
    (hb : Tendsto (fun j => (∫ y in U, F j y)+p j) atTop (𝓝 b)) :
    Tendsto (fun j => (∫ y in U, |F j y-G y|)+p j) atTop (𝓝 (b-∫ y in U, G y)) := by
  let H := fun j y => min (F j y) (G y)
  have hH : ∀ᶠ j in atTop, IntegrableOn (H j) U :=
    hF.mono fun j hj => hj.1.inf hG
  have hh : Tendsto (fun j => ∫ y in U, H j y) atTop (𝓝 (∫ y in U, G y)) := by
    refine tendsto_integral_filter_of_dominated_convergence G (hH.mono fun _ hj => hj.1)
      ?_ hG ?_
    · filter_upwards [hF] with j hj
      filter_upwards [ae_restrict_mem hU] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hj.2 _ hy) (hp _ hy))]
      exact min_le_right _ _
    filter_upwards [ae_restrict_mem hU] with y hy
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
    · filter_upwards [he y hy a ha] with j hj
      exact lt_min hj ha
    exact Eventually.of_forall fun _ => (min_le_right _ _).trans_lt ha
  have ht := (hb.add_const (∫ y in U, G y)).sub (hh.const_mul 2)
  rw [show b+(∫ y in U, G y)-2*(∫ y in U, G y) = b-(∫ y in U, G y) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hH,hF] with j hj hj'
  have hw : (fun y => |F j y-G y|)=(fun y => F j y+G y-2*H j y) := by
    funext y
    unfold H
    rcases le_total (F j y) (G y) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  have hm : IntegrableOn (fun y => F j y+G y) U := hj'.1.add hG
  rw [hw,integral_sub hm (hj.const_mul 2),integral_add hj'.1 hG,integral_const_mul]
  ring

end Planar.OP
