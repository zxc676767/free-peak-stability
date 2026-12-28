import ICZBase
import YJResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

def payoff (n : ℕ) (s c P Q Z : ℝ) :=
  P * price n s c + Q * price n s (-c) + Z * priceStar n s (-c)

def score (n : ℕ) (s P Q Z : ℝ) := sSup ((fun c => payoff n s c P Q Z) '' Ioo (-1:ℝ) 1)

def Balance (n : ℕ) (s c P Q Z : ℝ) : Prop :=
  P*(a n s c-q n s)=Q*(a n s (-c)-q n s)+Z*(aStar n s (-c)-q n s)

theorem star_anti (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    StrictAntiOn (aStar n s) (Ioo (-1:ℝ) 1) :=
  fun _ hu _ hv h => mul_lt_mul_of_pos_left (a_strict (reduced_pos hn hs) hu hv h)
    (factor_pos hn hs)

theorem star_cont (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ContinuousOn (aStar n s) (Ioo (-1:ℝ) 1) :=
  continuousOn_const.mul (a_cont (reduced_pos hn hs))

theorem star_support (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hd : d∈Ioo (-1:ℝ) 1) :
    priceStar n s d ≤ priceStar n s c+(d-c)*(aStar n s c-q n s) := by
  unfold priceStar aStar
  rw [←mean_eq hn hs]
  linarith only [mul_le_mul_of_nonneg_left (price_support (by omega)
    (reduced_pos hn hs) hc hd) (factor_pos hn hs).le]

theorem balance_exists (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hP : 0≤P) (hQ : 0≤Q) (hZ : 0≤Z) :
    ∃ c∈Ioo (-1:ℝ) 1, Balance n s c P Q Z := by
  obtain ⟨u,hu,heu⟩ := a_mean (by omega) hs
  obtain ⟨v,hv,hev⟩ := a_mean (by omega) (reduced_pos hn hs)
  have hev' : aStar n s v=q n s := by rw [aStar,hev,mean_eq hn hs]
  let z := min u v
  have hz : z∈Ioo (-1:ℝ) 0 := ⟨lt_min hu.1 hv.1,(min_le_left u v).trans_lt hu.2⟩
  have hz' : z≤-z := by linarith only [hz.2]
  have hb : Icc z (-z) ⊆ Ioo (-1:ℝ) 1 := fun _ hy =>
    ⟨hz.1.trans_le hy.1,hy.2.trans_lt (by linarith only [hz.1])⟩
  have hu' : u∈Ioo (-1:ℝ) 1 := ⟨hu.1,hu.2.trans zero_lt_one⟩
  have hv' : v∈Ioo (-1:ℝ) 1 := ⟨hv.1,hv.2.trans zero_lt_one⟩
  have hl := hb (left_mem_Icc.mpr hz')
  have hr := hb (right_mem_Icc.mpr hz')
  have h₁ := (a_strict hs).antitoneOn hl hu' (min_le_left u v)
  have h₂ := (a_strict hs).antitoneOn hu' hr (by linarith only [hu.2,hz.2] : u≤-z)
  have h₃ := (star_anti hn hs).antitoneOn hl hv' (min_le_right u v)
  have h₄ := (star_anti hn hs).antitoneOn hv' hr (by linarith only [hv.2,hz.2] : v≤-z)
  rw [heu] at h₁ h₂
  rw [hev'] at h₃ h₄
  have ha := (a_cont hs).mono hb
  have ha' : ContinuousOn (fun c => a n s (-c)) (Icc z (-z)) :=
    (a_cont hs).comp continuous_neg.continuousOn (fun _ h => YJ.flip (hb h))
  have hd : ContinuousOn (fun c => aStar n s (-c)) (Icc z (-z)) :=
    (star_cont hn hs).comp continuous_neg.continuousOn (fun _ h => YJ.flip (hb h))
  have hf : ContinuousOn (fun c => P*(a n s c-q n s) -
      (Q*(a n s (-c)-q n s) + Z*(aStar n s (-c)-q n s))) (Icc z (-z)) :=
    (continuousOn_const.mul (ha.sub continuousOn_const)).sub
      ((continuousOn_const.mul (ha'.sub continuousOn_const)).add
        (continuousOn_const.mul (hd.sub continuousOn_const)))
  obtain ⟨c,hc,hh⟩ := intermediate_value_Icc' hz' hf (show (0:ℝ)∈_ from ⟨by
    rw [neg_neg]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hP (sub_nonpos.mpr h₂)).trans
      (add_nonneg (mul_nonneg hQ (sub_nonneg.mpr h₁)) (mul_nonneg hZ (sub_nonneg.mpr h₃)))), by
    exact sub_nonneg.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ (sub_nonpos.mpr h₂))
      (mul_nonpos_of_nonneg_of_nonpos hZ (sub_nonpos.mpr h₄))).trans
      (mul_nonneg hP (sub_nonneg.mpr h₁)))⟩)
  exact ⟨c,hb hc,sub_eq_zero.mp hh⟩

end Planar.IDE
