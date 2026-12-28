import OKEst

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}
def factor (s u a b d γ : ℝ) := allowance s u a b d γ * (2*V₀ u+(1+2*s)*γ)

theorem rate_cont (hs : 0<1+2*s) (hu : 0<u) (a b d : ℝ) :
    ContinuousAt (factor s u a b d) 0 := by
  have ha : ContinuousAt (fun γ => (1 : ℝ)/LB.mass s u γ) 0 := by
    refine continuousAt_const.div ?_ (LB.mass_pos hs hu (by simp : (0:ℝ)≤0)).ne'
    unfold LB.mass
    fun_prop
  unfold factor allowance
  exact (ha.mul (by fun_prop)).mul (by fun_prop)

theorem rate_zero (hs : 0<1+2*s) (hu : 0<u) (a b d : ℝ) :
    factor s u a b d 0 = (1+2*s)/2 * price s u a b d := by
  have hj : FG.J 2 s 0 = (2/(1+2*s))*FG.J 1 s 0 := by
    have h := FG.J_next (n:=1) (s:=s) (adm hs)
    norm_num at h
    rw [h]
    ring
  have hv := vol_pos hu
  have h₁ := J1pos hs
  simp [factor,allowance,LB.mass,hj]
  field_simp
  ring


theorem upper_limit (hs : 0<1+2*s) (hu : 0<u)
    (ha : a∈Icc (0:ℝ) 1) (hb : b≤d) (h₃ : Balance s u a b d)
    (hr : (1+2*s)/2 * price s u a b d < r) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), FP.dist s (lawFn s u γ) /
      Real.sqrt (V.errorV s (lawFn s u γ)) < r := by
  rw [← rate_zero hs hu] at hr
  have he := (rate_cont hs hu a b d).tendsto.eventually (eventually_lt_nhds hr)
  have h : ∀ᶠ γ : ℝ in 𝓝 0, 0<1+γ*b :=
    (show ContinuousAt (fun γ => 1+γ*b) (0:ℝ) by fun_prop).eventually
      (eventually_gt_nhds (by norm_num))
  have h₁ : ∀ᶠ γ : ℝ in 𝓝 0, γ*a<1/4 :=
    (show ContinuousAt (fun γ => γ*a) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by norm_num))
  have h₂ : ∀ᶠ γ : ℝ in 𝓝 0, -s*(γ*a)<1/2 :=
    (show ContinuousAt (fun γ => -s*(γ*a)) (0:ℝ) by fun_prop).eventually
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
  refine (estimate hs hu ⟨hg.le,h₄.le⟩ ha hb h h₁.le h₂.le h₃).trans_eq ?_
  unfold factor
  field_simp
  ring

theorem exact_limit {H : ℝ} (hs : 0<1+2*s) (hu : 0<u) (hH : 0<H) (hc : c∈Ioo (-1:ℝ) 1)
    (hp : Prices s c u H) (ha : a∈Icc (0:ℝ) 1) (hb : b≤d)
    (h₃ : Balance s u a b d) (hm : price s u a b d = u*H) :
    Tendsto (fun ε => FP.dist s (lawFn s u (chooseγ s u ε)) / Real.sqrt ε)
      (𝓝[>] 0) (𝓝 ((1+2*s)/2 * (u*H))) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    exact ((hp.global hs hc hu hH).witness hs hc hu hH hr).mono fun _ h => h.2.2
  intro r hr
  rw [← hm] at hr
  filter_upwards [under_budget hs hu,(choose_limit hs hu).eventually
    (upper_limit hs hu ha hb h₃ hr)] with ε he hh
  rwa [he.2.2.2] at hh

end Planar.OK
