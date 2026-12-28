import OKWE

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {e : ℝ}
def factor₂ (s u b d e γ : ℝ) := allowance₂ s u b d e γ * (2*V₀ u+(1+2*s)*γ)

theorem rate_cont₂ (hs : 0<1+2*s) (hu : 0<u) (b d e : ℝ) :
    ContinuousAt (factor₂ s u b d e) 0 := by
  have ha : ContinuousAt (fun γ => (1 : ℝ)/LB.mass s u γ) 0 := by
    refine continuousAt_const.div ?_ (LB.mass_pos hs hu (by simp : (0:ℝ)≤0)).ne'
    unfold LB.mass
    fun_prop
  unfold factor₂ allowance₂
  exact (ha.mul (by fun_prop)).mul (by fun_prop)

theorem rate_zero₂ (hs : 0<1+2*s) (hu : 0<u) (b d e : ℝ) :
    factor₂ s u b d e 0 = (1+2*s)/2 * price₂ s u b d e := by
  have hj : FG.J 2 s 0 = (2/(1+2*s))*FG.J 1 s 0 := by
    have h := FG.J_next (n:=1) (s:=s) (adm hs)
    norm_num at h
    rw [h]
    ring
  have hv := vol_pos hu
  have h₁ := J1pos hs
  simp [factor₂,allowance₂,LB.mass,hj]
  field_simp
  ring


theorem upper_limit₂ (hs : 0<1+2*s) (hu : 0<u)
    (hb : 0≤b) (hd : 0≤d) (he' : 0≤e) (h₃ : Balance₂ s u b d e)
    (hr : (1+2*s)/2 * price₂ s u b d e < r) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), FP.dist s (lawFn s u γ) /
      Real.sqrt (V.errorV s (lawFn s u γ)) < r := by
  rw [← rate_zero₂ hs hu] at hr
  have he := (rate_cont₂ hs hu b d e).tendsto.eventually (eventually_lt_nhds hr)
  have h : ∀ᶠ γ : ℝ in 𝓝 0, γ*e*(1+u)<1 :=
    (show ContinuousAt (fun γ => γ*e*(1+u)) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by norm_num))
  have h₁ : ∀ᶠ γ : ℝ in 𝓝 0, γ*b<1/4 :=
    (show ContinuousAt (fun γ => γ*b) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by norm_num))
  have h₂ : ∀ᶠ γ : ℝ in 𝓝 0, -s*(γ*b)<1/2 :=
    (show ContinuousAt (fun γ => -s*(γ*b)) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds h,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂,mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with γ hg he h h₁ h₂ h₄
  have hg : 0<γ := hg
  have hv := vol_pos hu
  rw [LB.exact_gap hs hu hg.le,Real.sqrt_sq (by positivity)]
  refine lt_of_le_of_lt ?_ he
  rw [div_le_iff₀ (by positivity)]
  refine (estimate₂ hs hu ⟨hg.le,h₄.le⟩ hb hd he' h.le h₁.le h₂.le h₃).trans_eq ?_
  unfold factor₂
  field_simp
  ring


end Planar.OK
