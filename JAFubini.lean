import JAAux

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JA
variable {n : ℕ} {a b c x y t : ℝ}


theorem lin_translate (x : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioi (0:ℝ), f y) = ∫⁻ z in Ioi x, f (z-x) := by
  have he : (fun z : ℝ => z-x) '' Ioi x = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hz))
    intro hy
    exact ⟨y+x,mem_Ioi.mpr (lt_add_of_pos_left _ (mem_Ioi.mp hy)),add_sub_cancel_right _ _⟩
  have hd (z : ℝ) (_ : z ∈ Ioi x) : HasDerivAt (fun t : ℝ => t-x) 1 z :=
    (hasDerivAt_id' _).sub_const _
  have h := QL.jac measurableSet_Ioi hd (fun _ _ _ _ he => sub_left_inj.mp he) f
  rw [he] at h
  simpa using h

theorem lin_swap {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), f x y) =
    ∫⁻ z in Ioi (0:ℝ), ∫⁻ x in Ioo (0:ℝ) z, f x (z-x) := by
  let g := fun x z => if x < z then f x (z-x) else 0
  have hg : Measurable (Function.uncurry g) := Measurable.ite
    (measurableSet_lt measurable_fst measurable_snd)
    (hf.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))) measurable_const
  have hs : (∫⁻ x in Ioi (0:ℝ), ∫⁻ z in Ioi (0:ℝ), g x z) =
      ∫⁻ z in Ioi (0:ℝ), ∫⁻ x in Ioi (0:ℝ), g x z :=
    lintegral_lintegral_swap hg.aemeasurable
  refine Eq.trans ?_ (hs.trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun x hx => ?_)
    change (∫⁻ y in Ioi (0:ℝ), f x y) =
      ∫⁻ z in Ioi (0:ℝ), (Ioi x).indicator (fun z => f x (z-x)) z
    rw [lin_translate x,lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,inter_eq_self_of_subset_left (Ioi_subset_Ioi (le_of_lt hx))]
  · refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun z _ => ?_)
    change (∫⁻ x in Ioi (0:ℝ), (Iio z).indicator (fun x => f x (z-x)) x) = _
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,Iio_inter_Ioi]

theorem lin_scale (hx : 0 < x) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (0:ℝ) x, f t) =
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal x * f (x*u) := by
  have he : (fun t : ℝ => x*t) '' Ioo 0 1 = Ioo 0 x := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨mul_pos hx hz.1,mul_lt_of_lt_one_right hx hz.2⟩
    intro hy
    exact ⟨y/x,⟨div_pos hy.1 hx,(div_lt_one hx).mpr hy.2⟩,mul_div_cancel₀ _ hx.ne'⟩
  have hd (z : ℝ) (_ : z ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun t : ℝ => x*t) x z := by
    simpa using (hasDerivAt_id' z).const_mul x
  have h := QL.jac measurableSet_Ioo hd (fun _ _ _ _ he => mul_left_cancel₀ hx.ne' he) f
  rw [he,abs_of_pos hx] at h
  exact h

end Planar.JA
