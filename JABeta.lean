import JAPair

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}

theorem transform (ha : 0 < a) (hb : 0 < b) (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (pair z) ∂(law a).prod (law b)) =
      ∫⁻ s, ∫⁻ t, g (t,s) ∂betaLaw a b ∂law (a+b) := by
  let f := fun x y => ENNReal.ofReal (density a x) * ENNReal.ofReal (density b y) * g (pair (x,y))
  have hf : Measurable (Function.uncurry f) :=
    (((density_meas a).ennreal_ofReal.comp measurable_fst).mul
      ((density_meas b).ennreal_ofReal.comp measurable_snd)).mul (hg.comp pair_meas)

  have h := prod_weight ha hb (g ∘ pair) (hg.comp pair_meas)
  change (∫⁻ z, g (pair z) ∂(law a).prod (law b)) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), f x y at h
  rw [h,lin_swap hf,lin_law (add_pos ha hb)]
  refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
  have hm : Measurable (fun t => ENNReal.ofReal (betaD a b t)*g (t,x)) :=
    (betaD_meas a b).ennreal_ofReal.mul (hg.comp (measurable_id.prodMk measurable_const))
  change 0 < x at hx
  rw [lin_scale hx,lin_beta,←lintegral_const_mul _ hm]
  exact setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun _ ht =>
    jac_weight ha hb g hx ht)

theorem beta_prob (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (betaLaw a b) := by
  have he := transform ha hb (fun _ => 1) measurable_const
  constructor
  simpa using he.symm

theorem beta_gamma (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1/(z.1+z.2),z.1+z.2))
      ((law a).prod (law b)) ((betaLaw a b).prod (law (a+b))) := by
  haveI := beta_prob ha hb
  refine ⟨pair_meas,?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  erw [lintegral_map hg pair_meas,transform ha hb g hg,lintegral_prod _ hg.aemeasurable,
    lintegral_lintegral_swap (f:=fun s t => g (t,s)) (hg.comp measurable_swap).aemeasurable]

end Planar.JA
