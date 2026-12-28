import PRRoof
import BPBase
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The layer integral giving the total mass. All uses of Fubini are
justified by the input moment, including for unbounded supports. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.PR
open Ref CX
variable {s : ℝ} {F : ℝ → ℝ}
open Dimension
variable {n : ℕ} {m a b u v : ℝ} {x y : Space n}
variable {f : Space n → ℝ}

def layer (m : ℝ) (f : Space n → ℝ) (z : ℝ × Space n) :=
  if m * Real.exp (-z.1) ≤ f z.2 then m * Real.exp (-z.1) else 0

theorem layer_at_point (hm : 0 < m) (h₀ : 0 ≤ f x) (h₁ : f x ≤ m) :
    (∫ t in Ioi (0:ℝ), layer m f (t,x)) = f x := by
  rcases h₀.eq_or_lt with hx|hx
  · have he : (fun t => layer m f (t,x)) = fun _ => (0:ℝ) := by
      ext t
      exact if_neg (not_le.mpr (show f x < m*Real.exp (-t) from
        hx ▸ mul_pos hm (Real.exp_pos _)))
    rw [he,integral_zero,hx]
  let y := Real.log (m / f x)
  have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hx).mpr h₁)
  have he : (fun t => layer m f (t,x)) =
      (Ici y).indicator (fun t => m * Real.exp (-t)) := by
    ext t
    simp only [indicator,layer,mem_Ici,y,log_level hm hx]
  rw [he,← integral_Ici_eq_integral_Ioi,setIntegral_indicator measurableSet_Ici,
    Ici_inter_Ici,max_eq_right hy,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_neg_Ioi,Real.exp_neg]
  rw [show Real.exp y = m/f x from Real.exp_log (div_pos hm hx),inv_div,
    mul_div_cancel₀ _ hm.ne']

theorem layer_mass (hm : 0 < m) (hf : Measurable f)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ m)
    (hc : ∀ t > (0:ℝ), IsCompact {x | m * Real.exp (-t) ≤ f x})
    (hv : ∀ t > (0:ℝ), m * volume.real {x | m * Real.exp (-t) ≤ f x} = (F t)^n)
    (h0 : BP.moment n F 0 = 1) : Integrable f ∧ (∫ x, f x) = 1 := by
  have hk : Measurable (layer m f) := by
    unfold layer
    exact Measurable.ite (measurableSet_le (by fun_prop) (hf.comp measurable_snd))
      (by fun_prop) measurable_const
  have hlev (t : ℝ) : (fun x => layer m f (t,x)) =
      {x | m * Real.exp (-t) ≤ f x}.indicator (fun _ => m * Real.exp (-t)) := by
    ext x
    simp [layer,indicator]
  have he (t : ℝ) (ht : 0 < t) : (∫ x, layer m f (t,x)) = Real.exp (-t) * (F t)^n := by
    rw [hlev,integral_indicator_const _ (hc t ht).measurableSet,smul_eq_mul,← hv t ht]
    ring
  have hn (t : ℝ) (x : Space n) : 0 ≤ layer m f (t,x) := by
    unfold layer
    split
    · exact (mul_pos hm (Real.exp_pos _)).le
    · exact le_rfl
  have hmass : (∫ t in Ioi (0:ℝ), Real.exp (-t)*(F t)^n) = 1 := by
    simpa only [BP.moment,pow_zero,mul_one] using h0
  have hi : IntegrableOn (fun t => Real.exp (-t)*(F t)^n) (Ioi (0:ℝ)) := by
    by_contra h
    rw [integral_undef h] at hmass
    exact zero_ne_one hmass
  have hip : Integrable (layer m f) ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hlev]
      exact (integrable_indicator_iff (hc t ht).measurableSet).mpr
        (integrableOn_const.mpr (Or.inr (hc t ht).measure_lt_top))
    · apply hi.integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Real.norm_of_nonneg (hn t _),he t ht]
  have hfun : (fun x => ∫ t in Ioi (0:ℝ), layer m f (t,x)) = f :=
    funext fun x => layer_at_point hm (h₀ x) (h₁ x)
  refine ⟨hfun ▸ hip.integral_prod_right,?_⟩
  have hp := integral_prod_symm _ hip
  rw [hfun] at hp
  rw [← hp,integral_prod _ hip,← hmass]
  exact setIntegral_congr_fun measurableSet_Ioi he

end Planar.PR