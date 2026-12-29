import CenteredInformation
import JASample
import BPSumLaw
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z7
open JA
set_option maxHeartbeats 900000
open CX
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {U : Ω → ℝ} {V : Ω' → ℝ} {n : ℕ} {F : ℝ → ℝ} {c d x y t u v : ℝ}

def lifted (μ : Measure Ω) (U : Ω → ℝ) := (μ.prod noise).map (Z U)

theorem zm (h : Measurable U) : Measurable (Z U) :=
  (h.comp measurable_fst).add measurable_snd

theorem lp (h : Measurable U) : IsProbabilityMeasure (lifted μ U) :=
  isProbabilityMeasure_map (zm h).aemeasurable

theorem head (hu : Measurable U) (a : ℝ) :
    cdf (lifted μ U) a = ∫ t in Iic a, p μ U t := by
  letI := lp (μ:=μ) hu
  rw [cdf_eq_real,lifted,BP.Z_density _ hu,Measure.real,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (p_int μ hu).integrableOn
      (Eventually.of_forall (fun t => p_nonneg μ U t)),
    ENNReal.toReal_ofReal (integral_nonneg fun t => p_nonneg μ U t)]

theorem head_add (hu : Measurable U) (d a : ℝ) :
    cdf (lifted μ (fun x => U x+d)) (a+d) = cdf (lifted μ U) a := by
  letI := lp (μ:=μ) hu
  letI := lp (μ:=μ) (U:=fun x => U x+d) (hu.add measurable_const)
  rw [cdf_eq_real,cdf_eq_real,lifted,lifted,
    map_measureReal_apply (zm (hu.add measurable_const)) measurableSet_Iic,
    map_measureReal_apply (zm hu) measurableSet_Iic]
  congr 1
  ext z
  simp only [mem_preimage,mem_Iic,Z]
  constructor <;> intro h <;> linarith

def gap (μ : Measure Ω) (U : Ω → ℝ) (ν : Measure Ω') (V : Ω' → ℝ) (d t : ℝ) :=
  p ν V t - p μ (fun z => U z+d) t

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem rep (h : Match μ U ν V F n 0 c) (hd : 0 ≤ d) :
    Rep (gap μ U ν V d) (fun t => (Real.exp d)^(1/(n:ℝ))*F t) 0 c d n := by
  intro t ht
  simp only [gap,p]
  rw [tilt_shift,h.model t (hd.trans_lt ht),h.orig (t-d) (sub_pos.mpr ht),
    mul_pow ((Real.exp d)^(1/(n:ℝ))),CX.rroot (Real.exp_pos d).le h.npos,
    ← mul_sub,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem gapint (h : Match μ U ν V F n 0 c) (d : ℝ) :
    Integrable (gap μ U ν V d) :=
  (p_int ν h.ym).sub (p_int μ (h.xm.add measurable_const))

theorem gap_head (h : Match μ U ν V F n 0 c) (d a : ℝ) :
    (∫ t in Iic a, gap μ U ν V d t) =
       cdf (lifted ν V) a - cdf (lifted μ U) (a-d) := by
  rw [← head_add (μ:=μ) h.xm d (a-d), sub_add_cancel,head h.ym,head (h.xm.add measurable_const)]
  exact integral_sub (p_int ν h.ym).integrableOn
    (p_int μ (h.xm.add measurable_const)).integrableOn

theorem gap_tail (h : Match μ U ν V F n 0 c) (d a : ℝ) :
    (∫ t in Ioi a, gap μ U ν V d t) =
       cdf (lifted μ U) (a-d) - cdf (lifted ν V) a := by
  have hr := intervalIntegral.integral_Iic_add_Ioi (b:=a) (gapint h d).integrableOn
    (gapint h d).integrableOn
  have hi : (∫ t, gap μ U ν V d t) = 0 := by
    unfold gap
    rw [integral_sub (p_int ν h.ym) (p_int μ (h.xm.add measurable_const)),
      p_mass ν h.ym,p_mass μ (h.xm.add measurable_const),sub_self]
  rw [hi,gap_head h] at hr
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem gap_start (h : Match μ U ν V F n 0 c) (ht : t < d) :
    0 ≤ gap μ U ν V d t := by
  have h1 : p μ U (t-d) = 0 := p_zero h.xn (sub_neg.mpr ht)
  have h2 := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  have h3 : p μ (fun x => U x+d) t = 0 := by
    rw [p,tilt_shift,h2,mul_zero,mul_zero]
  rw [gap,h3,sub_zero]
  exact p_nonneg _ _ _


theorem negpoint {D : ℝ → ℝ} {A : Set ℝ} (ha : MeasurableSet A) (b : ℝ)
    (hh : (∫ t in A, D t) < 0) : ∃ t ∈ A, t ≠ b ∧ D t < 0 := by
  by_contra! h
  apply hh.not_le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem ha,ae_restrict_of_ae (ae_ne_real b)] with t ht hb
  exact h t ht hb

theorem positive_head (h : Match μ U ν V F n 0 c) (_hd : 0 ≤ d)
    (hx : cdf (lifted ν V) x < cdf (lifted μ U) (x-d)) :
    ∃ z, d < z ∧ z ≤ x ∧ gap μ U ν V d z < 0 := by
  obtain ⟨z,hz,hne,hn⟩ := negpoint measurableSet_Iic d
    ((gap_head h d x).trans_lt (sub_neg.mpr hx))
  exact ⟨z,lt_of_le_of_ne (le_of_not_gt fun l => hn.not_le (gap_start h l)) hne.symm,hz,hn⟩

theorem crossing (h : Match μ U ν V F n 0 c) (hd : 0 ≤ d) (hxy : x < y)
    (hx : cdf (lifted ν V) x < cdf (lifted μ U) (x-d)) :
    cdf (lifted ν V) y ≤ cdf (lifted μ U) (y-d) := by
  by_contra! hy
  obtain ⟨a,ha,hax,hna⟩ := positive_head h hd hx
  obtain ⟨b,hb,_,hnb⟩ := negpoint measurableSet_Ioi d
    ((gap_tail h d y).trans_lt (sub_neg.mpr hy))
  have hs : (∫ t in Ioc x y, gap μ U ν V d t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact ((rep h hd).middle (h.arc.mul (Real.rpow_pos_of_pos (Real.exp_pos d) _))
      h.npos h.scale hd a z b ha (hax.trans_lt hz.1) (hz.2.trans_lt hb) hna hnb).le
  rw [← intervalIntegral.integral_of_le hxy.le,← intervalIntegral.integral_Iic_sub_Iic
    (gapint h d).integrableOn (gapint h d).integrableOn,gap_head h,gap_head h] at hs
  linarith

theorem base_dom (h : Match μ U ν V F n 0 c) (y : ℝ) :
    cdf (lifted ν V) y ≤ cdf (lifted μ U) y := by
  by_contra! hy
  have he := gap_head h 0 y
  rw [sub_zero] at he
  obtain ⟨a,ha,han,hneg⟩ := negpoint measurableSet_Ioi 0
    ((gap_tail h 0 y).trans_lt (by simpa using sub_neg.mpr hy))
  have hpos : 0 < a := lt_of_le_of_ne
    (le_of_not_gt fun l => hneg.not_le (gap_start h l)) han.symm
  have hl : (∫ t in Iic y, gap μ U ν V 0 t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (ae_ne_real 0)] with t ht ht'
    change gap μ U ν V 0 t ≤ 0
    simp only [gap,add_zero] at hneg ⊢
    rcases lt_or_gt_of_ne ht' with h0|h0
    · rw [p_zero h.xn h0,p_zero h.yn h0,sub_zero]
    have hq := h.ratio h0 ((mem_Iic.mp ht).trans_lt (mem_Ioi.mp ha))
    have hle := hq.trans (mul_le_mul_of_nonneg_left (sub_neg.mp hneg).le (p_nonneg _ _ _))
    rw [mul_comm (p μ U t)] at hle
    exact sub_nonpos.mpr (le_of_mul_le_mul_left hle (by
      have hr := (sub_neg.mp hneg)
      exact (p_nonneg _ _ _).trans_lt hr))
  linarith

end Planar.Z7
