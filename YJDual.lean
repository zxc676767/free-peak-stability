import YHFee
import YJData
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YJ
open Ref YH
variable {n : ℕ} {s c d P Q r h : ℝ}


def score (n : ℕ) (s P Q : ℝ) : ℝ := sSup ((fun c => gain n s c P Q) '' Ioo (-1:ℝ) 1)

theorem gain_le (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q) :
    gain n s d P Q ≤ gain n s c P Q := by
  unfold Balance at hb
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left (price_support hn hs hc hd) hP,
    mul_le_mul_of_nonneg_left (price_support hn hs (flip hc) (flip hd)) hQ,
    congrArg (fun x => (d-c)*x) hb]

theorem gain_lt (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hp : 0<P+Q)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q) (he : c≠d) :
    gain n s d P Q < gain n s c P Q := by
  unfold Balance at hb
  unfold gain
  rcases hP.eq_or_lt with h|h
  · subst P
    have hq : 0<Q := by linarith only [hp]
    linarith only [mul_lt_mul_of_pos_left
      (price_support_lt hn hs (flip hc) (flip hd) (neg_injective.ne he)) hq,
      congrArg (fun x => (d-c)*x) hb]
  · linarith only [mul_lt_mul_of_pos_left (price_support_lt hn hs hc hd he) h,
      mul_le_mul_of_nonneg_left (price_support hn hs (flip hc) (flip hd)) hQ,
      congrArg (fun x => (d-c)*x) hb]

theorem score_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q) :
    score n s P Q = gain n s c P Q := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨c,hc,rfl⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact gain_le hn hs hP hQ hc hd hb

theorem le_score (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q)
    (hc : c∈Ioo (-1:ℝ) 1) : gain n s c P Q ≤ score n s P Q := by
  obtain ⟨d,hd,hb⟩ := balance_exists hn hs hP hQ
  rw [score_eq hn hs hP hQ hd hb]
  exact gain_le hn hs hP hQ hd hc hb

theorem zero_mem : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩

theorem baseline (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) :
    (P+Q)*price n s 0 ≤ score n s P Q := by
  simpa only [gain,neg_zero,add_mul] using le_score hn hs hP hQ zero_mem

theorem score_gap (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) :
    (P+Q)*price n s 0 < score n s P Q ↔ P≠Q := by
  constructor
  · rintro ht he
    rw [score_eq hn hs hP hQ zero_mem ((balance_zero hn hs).mpr he),gain,neg_zero,add_mul] at ht
    exact (lt_irrefl _) ht
  intro he
  obtain ⟨c,hc,hb⟩ := balance_exists hn hs hP hQ
  rw [score_eq hn hs hP hQ hc hb]
  have hp : 0<P+Q := by rcases lt_or_gt_of_ne he with h|h <;> linarith
  have hh : c≠0 := by rintro rfl; exact he ((balance_zero hn hs).mp hb)
  simpa only [gain,neg_zero,add_mul] using gain_lt hn hs hP hQ hp hc zero_mem hb hh

end Planar.YJ
