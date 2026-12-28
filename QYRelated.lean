import QYMoments

/-! The quantile statement in the concluding moment comparison of Section 8.
The quantile identity holds at every interior probability, even on plateaux. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

theorem reciprocal (hq : 0 < q) (hu : u ∈ Ioo (0:ℝ) 1) :
    u^(Compare.alpha q-1) = (V q u)⁻¹ := by
  have e : Compare.alpha q-1 = -(1/(q+1)) := by
    have hq' : 0 < q+1 := by positivity
    unfold Compare.alpha
    field_simp
  rw [V,e,Real.rpow_neg hu.1.le]

theorem clipped (h : MinCandidate q r H a c) (hq : 0 < q)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    quantile ((piLaw q).map (Y (bent a c))) (1-u) =
      min 1 (max 0 ((c*a)*u^(Compare.alpha q-1) - (c-1))) := by
  have hr := bent_radius h.knot h.slope h.cap
  have ht := V_mem hq hu
  rw [quantile_radius hr hq hu,reciprocal hq hu]
  have e : Y (bent a c) (V q u) =
      min 1 ((c*a)*(V q u)⁻¹ - (c-1)) := by
    rw [Y_eq _ ht,bent_eq _ _ ht.1,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne',
      hinge,mul_max_of_nonneg _ _ h.slope.le,mul_zero]
    by_cases h' : 0 ≤ c*(1-a/V q u)
    · rw [max_eq_left h',min_eq_right]
      · ring
      · rw [div_eq_mul_inv] at h'
        linarith only [h']
    · rw [max_eq_right (le_of_not_ge h'),min_eq_left]
      · ring
      · rw [div_eq_mul_inv] at h'
        linarith only [h']
  have hn := (Y_mem hr ht).1
  rw [e] at hn ⊢
  rw [max_eq_right (hn.trans (min_le_right _ _))]

theorem related_moments (h : Radius D) (hp : Prescribed D q r H) (hq : 0 < q) :
    IsProbabilityMeasure (piLaw q) ∧
    (∀ A : Set ℝ, MeasurableSet A →
       (piLaw q).real A = ∫ t in A ∩ Ioo (0:ℝ) 1, (q+1)*t^q) ∧
    (∀ᵐ t ∂piLaw q, Y D t ∈ Icc (0:ℝ) 1) ∧
    (∀ u ∈ Ioo (0:ℝ) 1, quantile ((piLaw q).map (Y D)) (1-u) =
       1 - (1-D (u^(1/(q+1))))/(u^(1/(q+1)))) ∧
    (∫ t, Y D t ∂piLaw q) = r-H ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*cdfL μ t) ∧
      (∫ t, (Y D t)^2 ∂piLaw q) = minMoment μ q ∧
      minMoment μ q = radiusW D q - 2*H + r^2) ∧
    (∫ u in Ioo (0:ℝ) 1, (Compare.alpha q*u^(Compare.alpha q-1))*
      quantile ((piLaw q).map (Y D)) (1-u)) = r := by
  refine ⟨piLaw_prob q, fun _ hA => piLaw_apply hq hA, (piLaw_support hq).mono
    (fun _ ht => Y_mem h ht),fun _ hu => (quantile_radius h hq hu).trans
    (Y_eq D (V_mem hq hu)),EY h hp hq,?_,(distorted h hp hq).2⟩
  obtain ⟨μ,hμ,hs,he⟩ := h.law
  obtain ⟨hh,hw⟩ := radius_moments hs he hq
  refine ⟨μ,hμ,hs,he,EY_sq h hs he hq,?_⟩
  rw [← hp.1,← hp.2,hh,hw,mStar_eq hs he hq,momW]
  ring

end Planar.QY

