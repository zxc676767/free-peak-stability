import ICZFee
import IDEBase
import IDBOpt
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

theorem star_support_lt (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (he : c≠d) :
    priceStar n s d < priceStar n s c+(d-c)*(aStar n s c-q n s) := by
  unfold priceStar aStar
  rw [←mean_eq hn hs]
  linarith only [mul_lt_mul_of_pos_left (price_support_lt (by omega)
    (reduced_pos hn hs) hc hd he) (factor_pos hn hs)]

theorem best (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q Z) :
    payoff n s d P Q Z ≤ payoff n s c P Q Z := by
  unfold Balance at hb
  unfold payoff
  linarith only [mul_le_mul_of_nonneg_left (price_support (by omega) hs hc hd) hP,
    mul_le_mul_of_nonneg_left (price_support (by omega) hs (YJ.flip hc) (YJ.flip hd)) hQ,
    mul_le_mul_of_nonneg_left (star_support hn hs (YJ.flip hc) (YJ.flip hd)) hZ,
    congrArg (fun x => (d-c)*x) hb]

theorem unique (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z)
    (hp : 0<P+Q+Z) (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1)
    (hb : Balance n s c P Q Z) (he : c≠d) :
    payoff n s d P Q Z < payoff n s c P Q Z := by
  unfold Balance at hb
  unfold payoff
  have h := congrArg (fun x => (d-c)*x) hb
  dsimp only at h
  have h₁ := price_support_lt (by omega) hs hc hd he
  have h₂ := price_support_lt (by omega) hs (YJ.flip hc) (YJ.flip hd) (neg_injective.ne he)
  have h₃ := star_support_lt hn hs (YJ.flip hc) (YJ.flip hd) (neg_injective.ne he)
  rcases hP.eq_or_lt with rfl|h₄
  · rcases hQ.eq_or_lt with rfl|h₅
    · linarith only [h,mul_lt_mul_of_pos_left h₃ (by simpa using hp : 0<Z)]
    · linarith only [h,mul_lt_mul_of_pos_left h₂ h₅,mul_le_mul_of_nonneg_left h₃.le hZ]
  · linarith only [h,mul_lt_mul_of_pos_left h₁ h₄,mul_le_mul_of_nonneg_left h₂.le hQ,
      mul_le_mul_of_nonneg_left h₃.le hZ]


theorem score_eq (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c P Q Z) :
    score n s P Q Z = payoff n s c P Q Z := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨c,hc,rfl⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact best hn hs hP hQ hZ hc hd hb

theorem le_score (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z)
    (hc : c∈Ioo (-1:ℝ) 1) : payoff n s c P Q Z ≤ score n s P Q Z := by
  obtain ⟨d,hd,hb⟩ := balance_exists hn hs hP hQ hZ
  rw [score_eq hn hs hP hQ hZ hd hb]
  exact best hn hs hP hQ hZ hd hc hb

theorem formula (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : IDB.Formula n s :=
  ICZ.fee_star hn hs

theorem premium (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) :
    price n s c < priceStar n s c :=
  IDB.premium hn hs (formula hn hs) hc

theorem base (n : ℕ) (s P Q : ℝ) : score n s P Q 0=YJ.score n s P Q := by
  simp only [score,YJ.score,payoff,YJ.gain,zero_mul,add_zero]

theorem gap (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z)
    (hu : 0≤u) (hv : 0≤v) (he : Q+Z=u+v) (hlt : Z<v) :
    score n s P Q Z < score n s P u v := by
  obtain ⟨c,hc,hb⟩ := balance_exists hn hs hP hQ hZ
  rw [score_eq hn hs hP hQ hZ hc hb]
  apply lt_of_lt_of_le _ (le_score hn hs hP hu hv hc)
  unfold payoff
  linarith only [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (premium hn hs (YJ.flip hc))),
    congrArg (fun x => x*price n s (-c)) he]

end Planar.IDE