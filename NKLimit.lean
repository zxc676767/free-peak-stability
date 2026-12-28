import NKInt
import NBResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

def rateBound (s u m C : ℝ) := allowance s u m C * (1+(1+2*s)*C)

theorem rate_cont (hs : 0<1+2*s) (hu : 0<u) (m : ℝ) :
    ContinuousAt (rateBound s u m) 0 := by
  have ha : ContinuousAt (fun C => (1 : ℝ)/LB.mass s u ((1+u)*C)) 0 := by
    refine continuousAt_const.div ?_ (LB.mass_pos hs hu (by simp : 0≤(1+u)*0)).ne'
    unfold LB.mass
    fun_prop
  unfold rateBound allowance
  exact (ha.mul (by fun_prop)).mul (by fun_prop)

theorem rate_zero (hs : 0<1+2*s) (hu : 0<u) (m : ℝ) :
    rateBound s u m 0 = (1+2*s)/2 * (price s m / V₀ u) := by
  have hj : FG.J 2 s 0 = (2/(1+2*s))*FG.J 1 s 0 := by
    have h := FG.J_next (n:=1) (s:=s) (adm hs)
    norm_num at h
    rw [h]
    ring
  have hv := vol_pos hu
  have h₁ := J1pos hs
  simp [rateBound,allowance,LB.mass,hj]
  field_simp
  ring

theorem scaled_gap (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m) (hC : 0<C) :
    V.errorV s (shiftLaw s u C m) = V.errorV s (lawFn s u ((1+u)*C)) ∧
    Real.sqrt (V.errorV s (shiftLaw s u C m)) = C / (1+(1+2*s)*C) := by
  have hγ : 0≤(1+u)*C := by positivity
  have hv : (1+u)*C / V₀ u = 2*C := by
    unfold V₀
    field_simp
    ring
  rw [shiftLaw,exact_gapA hs (angle_ok hu hm hC) hγ,LB.exact_gap hs hu hγ,hv,
    Real.sqrt_sq (by positivity)]
  exact ⟨rfl,by field_simp;ring⟩

theorem upper_limit (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m)
    (hr : (1+2*s)/2 * (price s m / V₀ u) < r) :
    ∀ᶠ C in 𝓝[>] (0:ℝ), FP.dist s (shiftLaw s u C m) /
      Real.sqrt (V.errorV s (shiftLaw s u C m)) < r := by
  rw [← rate_zero hs hu] at hr
  have he := (rate_cont hs hu m).tendsto.eventually (eventually_lt_nhds hr)
  have h₂ : ∀ᶠ C : ℝ in 𝓝 0, -s*C<1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually (eventually_lt_nhds
      (show -s*(0:ℝ)<1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds h₂,mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))] with C hC h h₂ h₁
  have hC : 0<C := hC
  rw [(scaled_gap hs hu hm hC).2]
  refine lt_of_le_of_lt ?_ h
  rw [div_le_iff₀ (by positivity : 0<C / (1+(1+2*s)*C))]
  refine (estimate hs hu hm hC h₁.le h₂.le).trans_eq ?_
  rw [rateBound,mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Planar.NK
