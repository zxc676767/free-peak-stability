import OKQuant
import LXQuantile

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F L : ℝ → ℝ}

def Left (s : ℝ) : Prop :=
  cutoff (ν s) (Z s) ≤ 1/2 ∧ cutoff (unit.prod (ν s)) (W s) ≤ 1/2

def Admissible (s : ℝ) (F L : ℝ → ℝ) (c : ℝ) :=
  c∈Ioo (-1:ℝ) 1 ∧ FG.objective F L c = F c ∧
    cutoff (ν s) (Z s) ≤ (1+c)/2 ∧ cutoff (ν s) (Z s) ≤ (1+-c)/2

def other (F L : ℝ → ℝ) (c : ℝ) := Real.sqrt (F (-c)*L (-c))

theorem other_strict (hs : 0<1+2*s) (hh : Left s) (hq : QData s F L)
    (hc : c∈Ioo (-1:ℝ) 1) (hy : c<y) (hy' : y≤0) :
    other F L c < other F L y := by
  letI := ν_prob hs
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have h₁ : -y∈Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith only [hy,hc.1]⟩
  have h₂ : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.2,by linarith only [hc.1]⟩
  have h₃ := median_side hf (Z_meas s) ((Z_pos hs).mono fun _ h => h.le)
    (Z_atomless hs 1) hh.1 h₁ (Ioo_subset_Icc_self h₂) (neg_nonneg.mpr hy') (neg_lt_neg hy)
  have h₄ := median_side hl (W_meas s) (W_nn hs)
    (W_atomless hs 1) hh.2 h₁ (Ioo_subset_Icc_self h₂) (neg_nonneg.mpr hy') (neg_lt_neg hy)
  have hp := HP.quantile_pos hf h₂
  have hr := HP.quantile_pos hl h₂
  exact Real.sqrt_lt_sqrt (mul_pos hp hr).le
    (mul_lt_mul h₃ h₄.le hr (hp.trans h₃).le)

theorem at_peak (hs : 0<1+2*s) (hh : Left s) (hq : QData s F L)
    (hp : LX.Peak F L c) : Admissible s F L c := by
  letI := ν_prob hs
  have hc := hp.1
  have hmono {y : ℝ} (hx : c<y) (hy : y≤0) := other_strict hs hh hq hc hx hy
  obtain ⟨⟨_,hf⟩,⟨_,hl⟩⟩ := hq
  have hu := (Z_pos hs).mono fun _ h => h.le
  have h0 : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have hz := HP.quantile_pos hf h0
  have hg : F 0 < other F L 0 := by
    rw [other,neg_zero]
    apply (Real.lt_sqrt hz.le).mpr
    rw [sq]
    exact mul_lt_mul_of_pos_left (strict_tilt hs hf hl) hz
  have hle : F 0 ≤ FG.objective F L c :=
    (show F 0 ≤ min (F 0) (other F L 0) from le_min le_rfl hg.le).trans
      (hp.2.2 (Ioo_subset_Icc_self h0))
  have hcn : c≤0 := by
    by_contra! h
    exact not_le.mpr (median_side hf (Z_meas s) hu (Z_atomless hs 1) hh.1 h0
      (Ioo_subset_Icc_self hc) le_rfl h) (hle.trans (min_le_left ..))
  have hmax (y : ℝ) (hy : c<y) (hy' : y≤0) : F y ≤ FG.objective F L c := by
    have h := hp.2.2 (show y∈Icc (-1:ℝ) 1 from
      ⟨(hc.1.trans hy).le,hy'.trans zero_le_one⟩)
    exact (min_le_iff.mp h).resolve_right
      (not_le.mpr ((min_le_right (F c) _).trans_lt (hmono hy hy')))
  have heq : FG.objective F L c = F c := by
    refine le_antisymm (min_le_left ..) ?_
    rcases hcn.eq_or_lt with h|h
    · exact h ▸ hle
    have hco : ContinuousOn F (Ioo (-1:ℝ) 1) := by
      simpa only [interior_Icc] using hf.strict.concaveOn.continuousOn_interior
    apply le_of_tendsto ((hco.continuousAt (isOpen_Ioo.mem_nhds hc)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi c)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds h)] with y hy hy'
    exact hmax y hy hy'.le
  refine ⟨hc,heq,?_,by linarith only [hh.1,hcn]⟩
  apply le_of_not_gt
  intro h
  obtain ⟨y,hy,hy'⟩ := exists_between (show c < 2*cutoff (ν s) (Z s)-1 from by linarith)
  have hy₀ : y≤0 := by linarith only [hh.1,hy']
  have hyi : y∈Ioo (-1:ℝ) 1 := ⟨hc.1.trans hy,hy₀.trans_lt zero_lt_one⟩
  obtain ⟨v,hv,ha⟩ := hf.split y hyi
  have hv' : v<1 := by
    by_contra! hh'
    linarith only [cutoff_le hf hyi (Z_meas s) hu ha hh',hy']
  have hx := tangent hf hyi hv ha (Ioo_subset_Icc_self hc) hy.ne
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((one_le_div hv).mpr hv'.le))
    (sub_nonpos.mpr hy.le)
  linarith only [hmax y hy hy₀,heq,hx,hn]

end Planar.OK
