import PLCut
import QPMarginal

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.PL
open QP
variable {n : ℕ} {a b C : ℝ}

variable {P : Measure (Vec n)} {p : Vec n → ℝ}

def clip (p : Vec n → ℝ) (K : Set (Vec n)) (j : ℕ) := K.indicator (fun x => min (p x) (j:ℝ))

theorem clip_box (hp : Density P p) {K : Set (Vec n)} (hK : IsCompact K) (j : ℕ) :
    Box (clip p K j) := by
  refine ⟨(hp.meas.min measurable_const).indicator hK.measurableSet,
    indicator_nonneg (fun x _ => le_min (hp.nn x) (Nat.cast_nonneg _)),
    K,j,hK,Nat.cast_nonneg _,?_⟩
  intro x
  by_cases hx : x ∈ K <;> simp [clip,hx]

theorem geomean (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ C) (ht' : t ≤ C) :
    s^a * t^b ≤ C := by
  rcases hs.trans hs' |>.eq_or_lt with h|h
  · rw [← h] at hs' ht' ⊢
    rw [le_antisymm hs' hs,Real.zero_rpow ha.ne',zero_mul]
  exact (mul_le_mul (Real.rpow_le_rpow hs hs' ha.le) (Real.rpow_le_rpow ht ht' hb.le)
    (Real.rpow_nonneg ht _) (Real.rpow_nonneg h.le _)).trans_eq
    (by rw [← Real.rpow_add h,hab,Real.rpow_one])

theorem power_bound (hp : Density P p) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (x y : Vec n) : p x ^ a * p y ^ b ≤ p (a • x+b • y) := by
  rcases (hp.nn x).eq_or_lt with h|hx
  · rw [← h,Real.zero_rpow ha.ne',zero_mul];exact hp.nn _
  rcases (hp.nn y).eq_or_lt with h|hy
  · rw [← h,Real.zero_rpow hb.ne',mul_zero];exact hp.nn _
  have hz : 0 < p (a • x+b • y) := hp.shape.1 hx hy ha.le hb.le hab
  have hc := hp.shape.2 (x:=x) (y:=y) hx hy ha.le hb.le hab
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy,← Real.exp_add,
    ← Real.exp_log hz,Real.exp_le_exp]
  simpa only [smul_eq_mul,mul_comm] using hc

theorem clip_cmp (hp : Density P p) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (A B : Set (Vec n)) (j : ℕ) (x y : Vec n) :
    clip p A j x ^ a * clip p B j y ^ b ≤
    clip p (image2 (fun x y => a • x+b • y) A B) j (a • x+b • y) := by
  have hn : 0 ≤ clip p (image2 (fun x y => a • x+b • y) A B) j (a • x+b • y) :=
    indicator_nonneg (fun x _ => le_min (hp.nn x) (Nat.cast_nonneg _)) _
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hz : a • x+b • y ∈ image2 (fun x y => a • x+b • y) A B := ⟨x,hx,y,hy,rfl⟩
      simp only [clip,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hz]
      have sx := le_min (hp.nn x) (Nat.cast_nonneg (α:=ℝ) j)
      have sy := le_min (hp.nn y) (Nat.cast_nonneg (α:=ℝ) j)
      exact le_min ((mul_le_mul (Real.rpow_le_rpow sx (min_le_left _ _) ha.le)
        (Real.rpow_le_rpow sy (min_le_left _ _) hb.le)
        (Real.rpow_nonneg sy _) (Real.rpow_nonneg (hp.nn _) _)).trans
          (power_bound hp ha hb hab x y))
        (geomean ha hb hab sx sy (min_le_right _ _) (min_le_right _ _))
    · rw [show clip p B j y = 0 from indicator_of_not_mem hy _,Real.zero_rpow hb.ne',mul_zero]
      exact hn
  · rw [show clip p A j x = 0 from indicator_of_not_mem hx _,Real.zero_rpow ha.ne',zero_mul]
    exact hn

end Planar.PL
