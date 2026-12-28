import YJData
import YHFee

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

/-- The signed difference of the two prices. -/
def cross (n : ℕ) (s t c : ℝ) := price n s c-t*price n s (-c)

theorem domain (hz : z∈Ioo (-1:ℝ) 0) (hc : c∈Icc z 0) : c∈Ioo (-1:ℝ) 1 :=
  ⟨hz.1.trans_le hc.1,hc.2.trans_lt zero_lt_one⟩

theorem z_mem (hz : z∈Ioo (-1:ℝ) 0) : z∈Ioo (-1:ℝ) 1 :=
  ⟨hz.1,hz.2.trans zero_lt_one⟩

theorem price_falls (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (ha : z≤c) (hb : c<d) :
    price n s d < price n s c := by
  have h := (a_strict hs).antitoneOn (z_mem hz) hc ha
  rw [he] at h
  exact (price_support_lt hn hs hc hd hb.ne).trans_le
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hb.le) (sub_nonpos.mpr h)))

theorem cross_strict (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s) : StrictAntiOn (cross n s t) (Icc z 0) := by
  intro c hc d hd hcd
  have h₁ := price_falls hn hs hz he (domain hz hc) (domain hz hd) hc.1 hcd
  have h₂ := price_falls hn hs hz he (YJ.flip (domain hz hd)) (YJ.flip (domain hz hc))
    (hz.2.le.trans (neg_nonneg.mpr hd.2)) (neg_lt_neg hcd)
  exact sub_lt_sub h₁ (mul_lt_mul_of_pos_left h₂ (zero_lt_one.trans ht))

theorem cross_cont (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (t : ℝ) (hz : z∈Ioo (-1:ℝ) 0) :
    ContinuousOn (cross n s t) (Icc z 0) := by
  have h : Icc z 0 ⊆ Ioo (-1:ℝ) 1 := fun _ hc => domain hz hc
  exact ((price_cont hn hs).mono h).sub
    (continuousOn_const.mul ((price_cont hn hs).comp continuous_neg.continuousOn
      (fun _ hc => YJ.flip (h hc))))

theorem cross_zero (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t) : cross n s t 0 < 0 := by
  rw [cross,neg_zero]
  exact sub_neg.mpr (lt_mul_of_one_lt_left (price_pos hn hs ⟨neg_one_lt_zero,zero_lt_one⟩) ht)

/-- In the interior regime the two prices meet exactly once between the
negative mean quantile and zero. -/
theorem crossing (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ht : 1<t)
    (hz : z∈Ioo (-1:ℝ) 0) (he : a n s z=q n s)
    (h : t*price n s (-z) < price n s z) :
    ∃ c∈Ioo z 0, price n s c=t*price n s (-c) ∧
      ∀ d∈Icc z 0, price n s d=t*price n s (-d) → d=c := by
  have h₀ := cross_zero hn hs ht
  have h₁ : 0<cross n s t z := sub_pos.mpr h
  obtain ⟨c,hc,hc'⟩ := intermediate_value_Icc' hz.2.le (cross_cont hn hs t hz)
    (show (0:ℝ)∈_ from ⟨h₀.le,h₁.le⟩)
  refine ⟨c,⟨hc.1.lt_of_ne (by rintro rfl;exact h₁.ne' hc'),
    hc.2.lt_of_ne (by rintro rfl;exact h₀.ne hc')⟩,sub_eq_zero.mp hc',?_⟩
  intro d hd hd'
  exact (cross_strict hn hs ht hz he).injOn hd hc ((sub_eq_zero.mpr hd').trans hc'.symm)

end Planar.YB
