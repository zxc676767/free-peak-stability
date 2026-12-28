import BAQImproved

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

variable {S H J : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

def AngularEquality (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2)) :=
  x ∉ interior K ∧ ¬ IGH.Clear s K F x ∧
  ∀ b y, YJ.fitScore s K F b y=YJ.joint s K F →
    let R := YJ.residual K F b y
    let C := ICW.supportMask K x
    let P := YJ.plus (σ (m+2)) R
    let Z := YJ.minus ((σ (m+2)).restrict C) R
    IGM.fit s K F C b y=IGM.peak s K F x ∧ 0<Z ∧
    (∀ᵐ ω ∂(σ (m+2)).restrict Cᶜ, 0≤R ω) ∧
    BAQ.factorAt (m+2) s (Z/(P+Z))=BAQ.factor (m+2) s

/-- Saturating the angular inequality constrains all unmarked minimizers. -/
theorem angular (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : OP.Aligned K S H J δ F)
    (hE : 0<relaxed K F)
    (hpeak : IGM.peak s K F x= YJ.joint s K F * BAQ.factor (m+2) s) :
    AngularEquality s K F x := by
  obtain ⟨_,_,_,hm⟩ := IGH.motion h hs
  have hn : 1<m+2 := by omega
  have hh := YG.joint_pos h hs ((PC.energy_iff h).mp hE)
  have hg := (lt_mul_of_one_lt_right hh (factor_gt_one hn hs)).trans_eq hpeak.symm
  refine ⟨fun hi => hg.ne (IGM.inside hm hn hs hi),
    fun he => hg.ne ((IGM.premium hm hn hs x).2.mpr he),?_⟩
  intro b y hy R C P Z
  let Q := YJ.minus ((σ (m+2)).restrict Cᶜ) R
  have h₀ : IGM.peak s K F x ≤ IGM.fit s K F C b y :=
    IGM.joint_le hm hn hs (ICW.mask_compact h.center h.body x).measurableSet b y
  obtain ⟨hi,he⟩ := fit_bound hn hs hm x b y
  rw [hy,← hpeak] at hi he
  have hf := le_antisymm hi h₀
  have hz : 0<Z := by
    refine (YJ.minus_nn _ _).lt_of_ne fun he => ?_
    have hc := (ICW.mask_compact h.center h.body x).measurableSet
    have ho : YJ.fitScore s K F b y = IGM.fit s K F C b y :=
      (IDE.free hn hs (YJ.residual_int hm b y) hc).2.mpr he.symm
    exact hg.ne (hy.symm.trans (ho.trans hf))
  refine ⟨hf,hz,?_,?_⟩ <;> have hx : extremeMass (m+2) s P Q Z := he.mp hf
  · have hq : Q=0 := by
      rcases hx with ht|ht
      · have hp : 0≤P := YJ.plus_nn _ _
        have hu : 0≤Q := YJ.minus_nn _ _
        linarith only [ht,hp,hu,hz]
      exact ht.1
    exact (IDE.mass_iff (C:=Cᶜ) (YJ.residual_int hm b y)).mp hq
  rcases hx with ht|⟨ht,he'⟩
  · have hp : 0≤P := YJ.plus_nn _ _
    have hu : 0≤Q := YJ.minus_nn _ _
    linarith only [ht,hp,hu,hz]
  simpa only [ht,zero_add] using he'

/-- Necessary conditions for equality in the global upper estimate.
This statement makes no assertion that the estimate is attained. -/
theorem saturation (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : OP.Aligned K S H J δ F)
    (hE : 0<relaxed K F) (he : a^2*relaxed K F≤1)
    (hu : upper m s ≤ a*IGM.peak s K F x/2)
    (hsat : upper m s = lower m s * BAQ.factor (m+2) s) :
    a*Real.sqrt (relaxed K F)=1 ∧ a^2*relaxed K F=1 ∧
    IGH.base s K F=lower m s ∧ IGH.model s K F x=upper m s ∧
    IGM.peak s K F x=YJ.joint s K F * BAQ.factor (m+2) s ∧ AngularEquality s K F x := by
  have hR := IGH.report h hs
  have h₁ := model_upper hs hR h.unit he x
  have h₂ := model_refined h hs x
  have hp := zero_lt_one.trans (factor_gt_one (by omega) hs)
  have h₃ := mul_le_mul_of_nonneg_right (hR.2.2 hE).1.2 hp.le
  have h₄ := h₃.trans_eq hsat.symm
  have hm := le_antisymm (h₂.trans h₄) (hu.trans h₁)
  have hb := (mul_left_inj' hp.ne').mp (le_antisymm h₃ ((hsat.symm.trans hm.symm).trans_le h₂))
  have ht := Real.sqrt_pos.mpr hE
  have hp' := (range hs).1.trans_le (range hs).2
  have h₅ : a*Real.sqrt (relaxed K F) * IGH.model s K F x = a*IGM.peak s K F x/2 := by
    rw [IGH.model,h.unit,mul_one]
    field_simp
    ring
  have h₆ : a*Real.sqrt (relaxed K F)=1 := by
    apply (mul_left_inj' hp'.ne').mp
    rw [one_mul,← hm, h₅]
    exact le_antisymm h₁ (hm.trans_le hu)
  have h₇ : IGM.peak s K F x=YJ.joint s K F * BAQ.factor (m+2) s := by
    have hh := hm.trans (hsat.trans (congrArg (· * BAQ.factor (m+2) s) hb.symm))
    rw [IGH.model,IGH.base,h.unit,mul_one] at hh
    field_simp at hh
    linarith only [hh]
  refine ⟨h₆,?_,hb,hm,h₇,angular hs h hE h₇⟩
  rw [←Real.sq_sqrt hE.le,←mul_pow,h₆,one_pow]

end Planar.BAQ
