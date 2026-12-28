import YBQuantile
import YJDual

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ
variable {n : ℕ} {s c d z t β : ℝ}

def P (t β : ℝ) := (t-β)/(t+1)
def Q (t β : ℝ) := t*(1+β)/(t+1)
def value (n : ℕ) (s t β : ℝ) := score n s (P t β) (Q t β)

def intercept (n : ℕ) (s t c : ℝ) :=
  t*((q n s-a n s c)-(q n s-a n s (-c))) /
    ((q n s-a n s c)+t*(q n s-a n s (-c)))

theorem P_nn (ht : 1<t) (hβ : β∈Icc (-1) t) : 0≤P t β :=
  div_nonneg (sub_nonneg.mpr hβ.2) (by linarith only [ht])

theorem Q_nn (ht : 1<t) (hβ : β∈Icc (-1) t) : 0≤Q t β :=
  div_nonneg (mul_nonneg (by linarith only [ht]) (by linarith only [hβ.1]))
    (by linarith only [ht])

theorem sum_pos (ht : 1<t) (hβ : β∈Icc (-1) t) : 0<P t β+Q t β := by
  rcases hβ.2.eq_or_lt with h|h
  · subst β
    have hp := zero_lt_one.trans ht
    exact add_pos_of_nonneg_of_pos (P_nn ht hβ) (by unfold Q; positivity)
  exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr h) (by linarith only [ht])) (Q_nn ht hβ)

theorem den_pos (hs : 0<1+(n:ℝ)*s) (ht : 1<t) (hz : z∈Ioo (-1:ℝ) 0)
    (he : a n s z=q n s) (hc : c∈Ico z 0) :
    0<(q n s-a n s c)+t*(q n s-a n s (-c)) := by
  have hd := domain hz (Ico_subset_Icc_self hc)
  have h₁ := (a_strict hs).antitoneOn (z_mem hz) hd hc.1
  have h₂ := a_strict hs hd (YJ.flip hd) (by linarith only [hc.2])
  rw [he] at h₁
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₁) (mul_pos (zero_lt_one.trans ht)
    (sub_pos.mpr (h₂.trans_le h₁)))

/-- Solving the balance equation also identifies the endpoint intercept
when the bias is the negative quantile of the reciprocal mean. -/
theorem balance_iff (hs : 0<1+(n:ℝ)*s) (ht : 1<t) (hz : z∈Ioo (-1:ℝ) 0)
    (he : a n s z=q n s) (hc : c∈Ico z 0) (β : ℝ) :
    Balance n s c (P t β) (Q t β) ↔ β=intercept n s t c := by
  have hp := den_pos hs ht hz he hc
  have ht' : 0<t+1 := by linarith only [ht]
  rw [Balance,P,Q,intercept,eq_div_iff hp.ne',div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_left_inj' ht'.ne']
  constructor <;> intro h <;> linarith only [h]

theorem intercept_range (hs : 0<1+(n:ℝ)*s) (ht : 1<t) (hz : z∈Ioo (-1:ℝ) 0)
    (he : a n s z=q n s) (hc : c∈Ico z 0) :
    intercept n s t c∈Ico (-1:ℝ) 0 ∧ (intercept n s t c= -1 ↔ c=z) := by
  have hp := den_pos hs ht hz he hc
  have hd := domain hz (Ico_subset_Icc_self hc)
  have h₁ := (a_strict hs).antitoneOn (z_mem hz) hd hc.1
  have h₂ := a_strict hs hd (YJ.flip hd) (by linarith only [hc.2])
  rw [he] at h₁
  have ht' : 0<t+1 := by linarith only [ht]
  unfold intercept
  refine ⟨⟨(le_div_iff₀ hp).mpr ?_,div_neg_of_neg_of_pos ?_ hp⟩,?_⟩
  · linarith only [mul_nonneg ht'.le (sub_nonneg.mpr h₁)]
  · exact mul_neg_of_pos_of_neg (zero_lt_one.trans ht) (by linarith only [h₂])
  rw [div_eq_iff hp.ne']
  constructor
  · intro h
    apply (a_strict hs).injOn hd (z_mem hz)
    rw [he]
    apply mul_left_cancel₀ ht'.ne'
    linarith only [h]
  intro h
  rw [h,he]
  ring

end Planar.YB
