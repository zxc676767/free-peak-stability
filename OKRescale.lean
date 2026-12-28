import OKGapFar
import OKStrictAspect


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ}

theorem price_interp (hs : 0<1+2*s) (_hu : 0<u) (hm : m∈Icc (0:ℝ) 1) (a b d r : ℝ) :
    price s u (m*a) (m*b) (m*d+(1-m)*r)
      ≤ m*price s u a b d + (1-m)*price s u 0 0 r := by
  letI := ν_prob hs
  have hi (a b d : ℝ) : Integrable (fun y => cost u a b d (T s y)) (ν s) :=
    ν_integrable.mpr (cost_int hs u a b d)
  unfold price
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi a b d).const_mul m) ((hi 0 0 r).const_mul (1-m))]
  apply integral_mono (hi ..) (((hi a b d).const_mul m).add ((hi 0 0 r).const_mul (1-m)))
  intro y
  let t := T s y
  change cost u (m*a) (m*b) (m*d+(1-m)*r) t ≤ m*cost u a b d t+(1-m)*cost u 0 0 r t
  unfold cost
  rw [show m*a+m*b*t=m*(a+b*t) by ring,abs_mul,abs_of_nonneg hm.1,
    show 1-(m*a+(m*d+(1-m)*r)*t)=m*(1-(a+d*t))+(1-m)*(1-(0+r*t)) by ring]
  refine le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hm.1,abs_of_nonneg (sub_nonneg.mpr hm.2)]
  simp only [zero_mul,add_zero,abs_zero,mul_zero]
  exact le_of_eq (by ring)

theorem scale_price (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hlt : u*F (-c)<F c) (hk : 0<k)
    (he : (1+2*s)/2<k ∨ cutoff (ν s) (Z s)=(1+c)/2) :
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ -k<b ∧ b≤0 ∧ 0≤d ∧ Balance s u a b d ∧ price s u a b d < F c := by
  obtain ⟨a,b,d,ha,hb',hb,hd,hbal,hlt'⟩ := strictFar hs hq hp hu hlt
  rcases he with he|he
  · exact ⟨a,b,d,ha,(neg_lt_neg he).trans_le hb',hb,hd,hbal,hlt'⟩
  let r := (1+2*s)/2
  have hr : 0<r := by unfold r;positivity
  have hr' : price s u 0 0 r=F c := by
    obtain ⟨⟨_,hf⟩,_⟩ := hq
    have h := ordinary_one hs hf hp.1 he
    simpa [price,cost,r,Z] using h
  have hb₀ : Balance s u 0 0 r := by
    have h := Z_mass hs
    unfold Z at h
    rw [integral_const_mul,ν_integral,pdf_T_mass] at h
    simpa [Balance,lin,r] using h.symm
  let m := min 1 (k/(r+1))
  have hm : 0<m := by unfold m;positivity
  have hm' : m≤1 := min_le_left _ _
  have h₀ := sub_nonneg.mpr hm'
  have h₁ := (le_div_iff₀ (show 0<r+1 by positivity)).mp
    (show m≤k/(r+1) from min_le_right _ _)
  refine ⟨m*a,m*b,m*d+(1-m)*r,⟨mul_nonneg hm.le ha.1,mul_le_one₀ hm' ha.1 ha.2⟩,
    ?_,mul_nonpos_of_nonneg_of_nonpos hm.le hb,by positivity,?_,?_⟩
  · change -r≤b at hb'
    linarith only [hm,h₁,mul_le_mul_of_nonneg_left hb' hm.le]
  · unfold Balance lin at hb₀ hbal ⊢
    linarith only [congrArg (m*·) hbal,congrArg ((1-m)*·) hb₀]
  apply (price_interp hs hu ⟨hm.le,hm'⟩ a b d r).trans_lt
  rw [hr']
  linarith only [mul_lt_mul_of_pos_left hlt' hm]

theorem gap_left (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) (hk : 0<k)
    (he : (1+2*s)/2<k ∨ cutoff (ν s) (Z s)=(1+c)/2) :
    ∃ r, r<sharp s F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u∈Iic (1:ℝ), 0<u → GoodFar k s u (chooseγ s u ε) r := by
  apply lift_closedFar hs (positive hs hp) isClosed_Iic
  intro u h hu
  have hlt : u*F (-c)<F c := (lt_div_iff₀ (fit hs hq (at_peak hs (left hs) hq hp)).2.1).mp
    (lt_of_le_of_lt h (aspect_strict hs hq hp).2)
  obtain ⟨a,b,d,ha,hb',hb,hd,hbal,hlt'⟩ := scale_price hs hq hp hu hlt hk he
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_lt_mul_of_pos_left hlt' (show 0<(1+2*s)/2 by positivity))
  unfold sharp
  rw [(at_peak hs (left hs) hq hp).2.1]
  exact ⟨r,hr',far_local hs hu hb' ha hb hd hbal hr⟩

end Planar.OK
