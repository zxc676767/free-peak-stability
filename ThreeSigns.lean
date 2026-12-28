import Pattern
import LogCurve
import ZeroCurve

/-! All three strict signs for the original pair of radii and the strict
comparison of the two actual moment curves. No differentiability of a
radius is assumed. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Compare
open Delta
variable {D E : ℝ → ℝ} {p b q : ℝ}

theorem integral_jet (hd : Radius D) (he : Radius E) (hq : 0 < q) :
    (∫ t in J, gapZ D E t * wt q (fun s => -mix D E s) t) = -M (diff D E) q ∧
    (∫ t in J, gapZ D E t * wt q (fun s => mix D E s * (-Real.log s)) t) =
      -deriv (M (diff D E)) q ∧
    (∫ t in J, gapZ D E t * wt q (fun s => mix D E s * hlog q s) t) =
      deriv (deriv (M (diff D E))) q + 2*deriv (M (diff D E)) q / q := by
  have hf := nice_diff hd he
  obtain ⟨_,_,h₁,h₂⟩ := mellin_jet hf hq
  rw [h₂,h₁,show 2 * M (fun t => diff D E t * Real.log t) q / q =
    (2/q) * M (fun t => diff D E t * Real.log t) q by ring]
  unfold M
  rw [← integral_const_mul]
  have hi : Integrable (fun t : ℝ => t^(q-1) * (diff D E t * Real.log t)) unitM := by
    simpa only [pow_one] using mellin_integrable hf 1 hq
  rw [← integral_add (mellin_integrable hf 2 hq) (hi.const_mul _),← integral_neg,← integral_neg]
  refine ⟨?_,?_,?_⟩ <;> apply integral_congr_ae <;> filter_upwards with t <;>
    simp only [wt,diff,hlog] <;> ring

/-- Eq. (8.10) in derivative notation. -/
theorem three_signs (hd : Radius D) (hp : p ∈ Ico (0:ℝ) 1)
    (hb : b ∈ J) (hq : 0 < q) (hu : q ≤ 1)
    (h0 : mStar D q = mStar (Dplus p b) q)
    (h1 : mStar D (q+1) = mStar (Dplus p b) (q+1))
    (hne : ¬ ∀ t ∈ J, D t = Dplus p b t) :
    let I := M (diff D (Dplus p b))
    0 < I q ∧ 0 < deriv I q ∧ deriv (deriv I) q + 2*deriv I q/q < 0 := by
  have he := Dplus_radius hp hb
  have hz := make_pattern hd hp hb hq h0 h1 hne
  obtain ⟨hA,hB,hC⟩ := integral_jet hd he hq
  have a := prefix_strict hq hb hz (neg_curve hd hp hb hq)
  have c := prefix_strict hq hb hz (log_curve hd he hq hu)
  have d := prefix_strict hq hb hz (log2_curve hd he hq hu)
  rw [hA] at a
  rw [hB] at c
  rw [hC] at d
  exact ⟨neg_neg_iff_pos.mp a, neg_neg_iff_pos.mp c,d⟩

variable {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

theorem strict_pair (h : Profile D ν) (h' : Profile (Dplus p b) ν')
    (hp : p ∈ Ico (0:ℝ) 1) (hb : b ∈ J) (hq : 0 < q) (hu : q ≤ 1)
    (h0 : mStar D q = mStar (Dplus p b) q)
    (h1 : mStar D (q+1) = mStar (Dplus p b) (q+1))
    (hne : ¬ ∀ t ∈ J, D t = Dplus p b t) :
    detAt (P ν') q < detAt (P ν) q ∧ radiusW D q < radiusW (Dplus p b) q := by
  have hi := nice_diff h.toRadius h'.toRadius
  obtain ⟨hA,hB,hC⟩ := three_signs h.toRadius hp hb hq hu h0 h1 hne
  refine ⟨?_,W_strict hq hA (W_diff h.toRadius h'.toRadius hq h0)⟩
  exact comparison (I := M (diff D (Dplus p b))) hq hu (fun _ hv => mellin_diff h h' hv)
    (fun _ hv => (h'.regular hv).2.1) (fun _ hv => (mellin_jet hi hv).1)
    (h'.regular hq).2.2 (mellin_jet hi hq).2.1
    (h.estimates hq hu) (h'.estimates hq hu) hA.le hB hC.le

theorem equal_pair (h : Profile D ν) (h' : Profile E ν') (hq : 0 < q)
    (he : ∀ t ∈ J, D t = E t) :
    detAt (P ν) q = detAt (P ν') q ∧ radiusW D q = radiusW E q := by
  have hz (v : ℝ) : M (diff D E) v = 0 := by
    unfold M
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [diff,gapZ_eq _ _ ht,he t ht,sub_self,mul_zero,mul_zero]
  constructor
  · apply detAt_congr hq
    intro v hv
    apply sub_eq_zero.mp
    rw [mellin_diff h h' hv,hz,mul_zero]
  · have heq : mStar D q = mStar E q := by
      unfold mStar
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [he t ht]
    exact (sub_eq_zero.mp ((W_diff h.toRadius h'.toRadius hq heq).trans
      (by rw [hz,mul_zero]))).symm

end Planar.Compare
