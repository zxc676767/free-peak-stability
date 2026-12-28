import NKScore
import NKLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def shiftC (s u ε : ℝ) := chooseγ s u ε / (1+u)

theorem shiftC_limit (hs : 0<1+2*s) (hu : 0<u) :
    Tendsto (shiftC s u) (𝓝[>] 0) (𝓝[>] 0) := by
  have ha := ((choose_limit hs hu).mono_right nhdsWithin_le_nhds).div_const (1+u)
  rw [zero_div] at ha
  refine tendsto_nhdsWithin_iff.mpr ⟨ha,?_⟩
  filter_upwards [under_budget hs hu] with ε hε
  exact div_pos hε.2.1 (by positivity)

theorem tandem (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m) (hC : 0<C) :
    Law s (shiftLaw s u C m) ∧
    Observations s (lawFn s u ((1+u)*C)) (shiftLaw s u C m) := by
  have hc : 0≤(1+u)*C := by positivity
  obtain ⟨hg,hM,hL⟩ := normalizedA hs (angle_ok hu hm hC) hc
  obtain ⟨hf,hM',hL'⟩ := LB.normalized hs hu hc
  refine ⟨hg,hM'.trans hM.symm,(scaled_gap hs hu hm hC).1.symm,?_,
    fun _ _ ha hb => anchored_slope hs hu hc ha hb⟩
  intro y hy
  refine ⟨vec (angle m C*T s y),?_⟩
  rw [shiftLaw,hL y hy,hL' y hy]
  rfl

/-- The very same mixed-area observations, even before taking absolute
values or limits, occur at strictly separated free-peak distances on
the square-root deficit scale. Both inputs are exact probability laws. -/
theorem separation (hs : 0<1+2*s) :
    ∃ u m r R : ℝ, 1<u ∧ 0<m ∧ 0<r ∧ r<R ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let f := lawFn s u (chooseγ s u ε)
      let g := shiftLaw s u (shiftC s u ε) m
      Law s f ∧ Law s g ∧ V.errorV s f=ε ∧ V.errorV s g=ε ∧ Observations s f g ∧
      FP.dist s g/Real.sqrt ε < r ∧ R < FP.dist s f/Real.sqrt ε := by
  obtain ⟨u,m,h,hu',hm,hh,hp,hq⟩ := LB.separation_scalar hs
  have hu := zero_lt_one.trans hu'
  have hv := vol_pos hu
  have h₀ : 0 ≤ (1+2*s)/2 * (price s m/V₀ u) :=
    mul_nonneg (by positivity) (div_nonneg (price_nn ..) hv.le)
  have hl : (1+2*s)/2 * (price s m/V₀ u) < (1+2*s)/2 * (u*h) := by
    refine mul_lt_mul_of_pos_left ((div_lt_iff₀ hv).mpr ?_) (by positivity)
    rwa [mul_comm (u*h)]
  obtain ⟨r,hr,hr'⟩ := exists_between hl
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  have hmem : (0:ℝ)∈Ioo (-1:ℝ) 1 := by norm_num
  have hlow := (hp.global hs hmem hu hh).witness hs hmem hu hh hR'
  have hupp := (shiftC_limit hs hu).eventually (upper_limit hs hu hm hr)
  refine ⟨u,m,r,R,hu',hm,h₀.trans_lt hr,hR,?_⟩
  filter_upwards [hlow,hupp,under_budget hs hu] with ε h₁ h₂ he
  have hC : 0<shiftC s u ε := div_pos he.2.1 (by positivity)
  obtain ⟨hg,hobs⟩ := tandem hs hu hm hC
  rw [show (1+u)*shiftC s u ε=chooseγ s u ε from mul_div_cancel₀ _ (by positivity)] at hobs
  have hg' := hobs.variance.symm.trans h₁.2.1
  rw [hg'] at h₂
  exact ⟨h₁.1,hg,h₁.2.1,hg',hobs,h₂,h₁.2.2⟩

theorem mixed_insufficient (hs : 0<1+2*s) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f g : E → ℝ,
      Law s f ∧ Law s g ∧ V.errorV s f=ε ∧ V.errorV s g=ε ∧ M f=M g ∧
      (∀ y>0, ∃ z:E, level g y=LP.move z (level f y)) ∧
      (∀ a b, 0<a → a<b → ∀ z w P,
        LH.score s a b g z P = LH.score s a b f w P ∧
        ∀ y>0, KL.Plane.mixed (JGTV.H s a b g z y) P =
          KL.Plane.mixed (JGTV.H s a b f w y) P) ∧
      FP.dist s g + δ * Real.sqrt ε < FP.dist s f := by
  obtain ⟨u,m,r,R,_,_,_,hr,h⟩ := separation hs
  refine ⟨R-r,sub_pos.mpr hr,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε he hp
  obtain ⟨hf,hg,hf',hg',ho,hg'',hf''⟩ := he
  refine ⟨_,_,hf,hg,hf',hg',ho.peak,ho.shift,
    fun _ _ ha hb z w P => ⟨ho.score_eq hf ha hb z w P,
      fun _ hy => ho.mixed_eq hf ha hb hy z w P⟩,?_⟩
  have hsq := Real.sqrt_pos.mpr (show 0<ε from hp)
  linarith only [(div_lt_iff₀ hsq).mp hg'',(lt_div_iff₀ hsq).mp hf'']

end Planar.NK
