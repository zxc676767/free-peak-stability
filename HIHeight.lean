import FPBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HI
open Dimension ND Ref BP BL PR
variable {n m : ℕ} {s c t u v a b r y y' : ℝ} {f g : Space n → ℝ}

theorem height_fiber (ha : 0 < a) (hf : Law s f) (x : Space n) :
    Integrable (fun y => layer a f (y,x)) ∧ (∫ y, layer a f (y,x)) = f x := by
  have he : (∫ y, layer a f (y,x)) = f x := by
    rcases (hf.nonneg x).eq_or_lt with hx|hx
    · have hz : (fun y => layer a f (y,x)) = fun _ => (0:ℝ) := by
        ext y
        exact if_neg (not_le.mpr (hx ▸ mul_pos ha (Real.exp_pos _)))
      rw [hz,integral_zero,hx]
    let u := Real.log (a/f x)
    have hi : (fun y => layer a f (y,x)) = (Ici u).indicator (fun y => a * Real.exp (-y)) := by
      ext y
      simp only [indicator,layer,mem_Ici,u,log_level ha hx]
    rw [hi,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
        integral_exp_neg_Ioi,Real.exp_neg,show Real.exp u = a/f x from Real.exp_log (div_pos ha hx),
        inv_div,mul_div_cancel₀ _ ha.ne']
  refine ⟨?_,he⟩
  by_cases hp : 0<f x
  · by_contra hi
    exact hp.ne ((integral_undef hi).symm.trans he)
  have hz : (fun y => layer a f (y,x)) = fun _ => (0:ℝ) := by
    ext y
    exact if_neg (not_le.mpr ((not_lt.mp hp).trans_lt (mul_pos ha (Real.exp_pos _))))
  rw [hz]
  exact integrable_zero _ _ _

theorem height_prod (ha : 0<a) (hf : Law s f) :
    Integrable (layer a f) (volume.prod volume) := by
  have hk : Measurable (layer a f) := by
    unfold layer
    exact Measurable.ite (measurableSet_le (by fun_prop) (hf.usc.measurable.comp measurable_snd))
      (by fun_prop) measurable_const
  apply (integrable_prod_iff' hk.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun x => (height_fiber ha hf x).1,?_⟩
  apply hf.integrable.congr
  have hn (y : ℝ) (x : Space n) : 0 ≤ layer a f (y,x) := by
    unfold layer
    split
    · exact (mul_pos ha (Real.exp_pos _)).le
    exact le_rfl
  filter_upwards with x
  simp only [Real.norm_of_nonneg (hn _ x),(height_fiber ha hf x).2]

def gap (a : ℝ) (f g : Space n → ℝ) (y : ℝ) :=
  ∫ x, |layer a f (y,x)-layer a g (y,x)|

theorem gap_nn (a : ℝ) (f g : Space n → ℝ) (y : ℝ) : 0 ≤ gap a f g y :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem height_mono (ha : 0<a) {x : Space n} (hx : f x ≤ g x) :
    (fun y => layer a f (y,x)) ≤ (fun y => layer a g (y,x)) := by
  intro y
  dsimp only [layer]
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' (h.trans hx))
  · exact (mul_pos ha (Real.exp_pos _)).le
  exact le_rfl

theorem vertical (ha : 0<a) (hf : Law s f) (hg : Law s g) (x : Space n) :
    (∫ y, |layer a f (y,x)-layer a g (y,x)|) = |f x-g x| := by
  obtain ⟨hi,hv⟩ := height_fiber ha hf x
  obtain ⟨hj,hw⟩ := height_fiber ha hg x
  refine (TD.abs_int hi hj ?_).trans (by rw [hv,hw])
  exact (le_total (f x) (g x)).imp (fun h => height_mono ha h) (fun h => height_mono ha h)

theorem height_tv (ha : 0<a) (hf : Law s f) (hg : Law s g) :
    Integrable (gap a f g) ∧ (∫ y, gap a f g y) = 2*BL.tv f g := by
  have hp : Integrable (fun p => |layer a f p - layer a g p|) (volume.prod volume) :=
    ((height_prod ha hf).sub (height_prod ha hg)).abs
  refine ⟨hp.integral_prod_left,?_⟩
  unfold gap tv
  rw [← integral_prod _ hp,integral_prod_symm _ hp]
  simp only [vertical ha hf hg]
  ring

end Planar.HI
