import IDEQuant
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

theorem window (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ z∈Ioo (-1:ℝ) 0, Icc z (-z) ⊆ Ioo (-1:ℝ) 1 ∧
      ∀ P Q Z : ℝ, 0≤P → 0≤Q → 0≤Z → ∃ c∈Icc z (-z), Balance n s c P Q Z := by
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
  refine ⟨z,hz,hb,?_⟩
  intro P Q Z hP hQ hZ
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
  exact ⟨c,hc,sub_eq_zero.mp hh⟩


def extra (n : ℕ) (s c : ℝ) := priceStar n s (-c)-price n s (-c)

theorem limits (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ l>0, ∃ u>0, ∀ P Q Z : ℝ, 0≤P → 0≤Q → 0≤Z →
      ∃ c∈Ioo (-1:ℝ) 1, score n s P Q Z=payoff n s c P Q Z ∧
        l≤extra n s c ∧ extra n s c≤u := by
  obtain ⟨z,hz,hi,hb⟩ := window hn hs
  have hne : (Icc z (-z)).Nonempty := ⟨0,hz.2.le,neg_nonneg.mpr hz.2.le⟩
  have hr : MapsTo (fun x : ℝ => -x) (Icc z (-z)) (Ioo (-1:ℝ) 1) :=
    fun _ hc => YJ.flip (hi hc)
  have hc : ContinuousOn (extra n s) (Icc z (-z)) :=
    (continuousOn_const.mul ((price_cont (by omega) (reduced_pos hn hs)).comp
      continuous_neg.continuousOn hr)).sub ((price_cont (by omega) hs).comp continuous_neg.continuousOn hr)
  obtain ⟨a,ha,hl⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b,hb',hu⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hp (c) (h : c∈Icc z (-z)) : 0<extra n s c := sub_pos.mpr (premium hn hs (hr h))
  refine ⟨_,hp a ha,_,hp b hb',?_⟩
  intro P Q Z hP hQ hZ
  obtain ⟨c,hh,he⟩ := hb P Q Z hP hQ hZ
  exact ⟨c,hi hh,score_eq hn hs hP hQ hZ (hi hh) he,hl hh,hu hh⟩
end Planar.IDE