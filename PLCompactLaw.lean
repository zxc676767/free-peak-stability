import PLTensor
import PLClip
import PLResult
import PLInfinite

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.PL
open QP
variable {n : ℕ} {a b C : ℝ}

variable {P : Measure (Vec n)} [IsFiniteMeasure P] {p : Vec n → ℝ}

theorem clip_tendsto (hp : Density P p) {K : Set (Vec n)} (hK : IsCompact K) :
    Tendsto (fun j => ∫ x, clip p K j x) atTop (𝓝 (P.real K)) := by
  have hi : Integrable p := by
    refine ⟨hp.meas.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp.nn)]
    have hm := measure_lt_top P univ
    rw [hp.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
    exact hm
  have he : P.real K = ∫ x, K.indicator p x := by
    rw [Measure.real,hp.law,withDensity_apply _ hK.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hp.nn),
      ENNReal.toReal_ofReal (integral_nonneg hp.nn),integral_indicator hK.measurableSet]
  rw [he]
  apply tendsto_integral_of_dominated_convergence p
  · exact fun j => (clip_box hp hK j).meas.aestronglyMeasurable
  · exact hi
  · intro j
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg ((clip_box hp hK j).nn x)]
    by_cases hx : x ∈ K
    · simp [clip,hx]
    · simpa [clip,hx] using hp.nn x
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (p x))] with j hj
    by_cases hx : x ∈ K <;> simp [clip,hx,min_eq_left hj]

theorem finite_lc (hp : Density P p) (A B : Set (Vec n)) (hA : IsCompact A)
    (hB : IsCompact B) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    P.real A ^ a * P.real B ^ b ≤ P.real (image2 (fun x y => a • x + b • y) A B) := by
  have hC : IsCompact (image2 (fun x y => a • x+b • y) A B) := by
    have e : image2 (fun x y => a • x+b • y) A B =
        (fun z : Vec n × Vec n => a • z.1+b • z.2) '' (A ×ˢ B) := by
      ext x
      constructor
      · rintro ⟨p,hp,q,hq,rfl⟩
        exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
      rintro ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
      exact ⟨p,hp,q,hq,rfl⟩
    rw [e]
    exact (hA.prod hB).image (by fun_prop)
  have hx := (Real.continuousAt_rpow_const _ a (Or.inr ha.le)).tendsto.comp (clip_tendsto hp hA)
  have hy := (Real.continuousAt_rpow_const _ b (Or.inr hb.le)).tendsto.comp (clip_tendsto hp hB)
  refine le_of_tendsto_of_tendsto (hx.mul hy) (clip_tendsto hp hC) ?_
  filter_upwards with j
  exact tensor (fun h k hk => prekopa h k hk) ha hb hab (clip_box hp hA j) (clip_box hp hB j)
    (clip_box hp hC j) (clip_cmp hp ha hb hab A B j)

end Planar.PL
