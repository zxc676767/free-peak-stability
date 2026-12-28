import LGTotal

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB.Patch
open Dimension ND Ref BP BL PR
variable {s c u t γ η L r B D d β H ρ α δ v : ℝ} {F : Set E} {p : ℝ → E}
  {z x : E} {i : Face}
local instance : IsFiniteMeasure unit := by unfold unit JW.unit; infer_instance
local instance : SFinite pos := by unfold pos JW.pos; infer_instance

theorem balance (u H η : ℝ) (z : E) :
    -(u^2*H)*rate u (false,0) η z + u*H*rate u (false,1) η z +
    u*(-H*rate u (true,0) η z)+u*H*rate u (true,1) η z = u*H := by
  norm_num [rate,outer]
  ring

def cushion (u H B : ℝ) := B*H*(u^2+4*u+2)

theorem uniform_score (M : Bounded u B η z) (hu : 0 < u) (hH : 0 < H) (hd : 0 < δ)
    {φ : ℝ} (ht : 0 ≤ φ) :
    u*H - δ*cushion u H B - (3+u)*φ ≤ score u H η z δ φ := by
  have h1 := mul_nonneg (by positivity : 0 ≤ δ*(u^2*H))
    (sub_nonneg.mpr (abs_le.mp (M.rates (false,0))).1)
  have h2 := mul_nonneg (by positivity : 0 ≤ 2*δ*(u*H))
    (sub_nonneg.mpr (abs_le.mp (M.rates (false,1))).2)
  have h3 := mul_nonneg (by positivity : 0 ≤ 2*δ*H)
    (sub_nonneg.mpr (abs_le.mp (M.rates (true,0))).1)
  have h4 := mul_nonneg (by positivity : 0 ≤ 2*δ*(u*H))
    (sub_nonneg.mpr (abs_le.mp (M.rates (true,1))).2)
  unfold score cushion
  linarith only [balance u H η z,h1,h2,h3,h4,mul_nonneg hd.le ht]

theorem choose (hs : 0 < 1+2*s) (hu : 0 < u) (hH : 0 < H) (hB : 0 < B)
    {a : ℝ} (ha : a < u*H) :
    ∃ δ L : ℝ, Fine u δ L ∧ ∀ᶠ γ in 𝓝[>] (0:ℝ),
      ∀ η z, Bounded u B η z → a ≤ score u H η z δ (tax s B L γ) := by
  have hw : 0 < cushion u H B := by unfold cushion; positivity
  let δ := min (min (1/3) (u/3)) ((u*H-a)/(2*cushion u H B))
  have hδ : 0 < δ := by
    have := sub_pos.mpr ha
    unfold δ; positivity
  have hm : δ ≤ min (1/3) (u/3) := min_le_left _ _
  let L := width u δ
  have h : Fine u δ L := fine hδ (by linarith [hm.trans (min_le_left _ _)])
    (by linarith [hm.trans (min_le_right _ _)])
  have ht : a < u*H - δ*cushion u H B := by
    have hx := (le_div_iff₀ (by positivity : 0 < 2*cushion u H B)).mp
      (show δ ≤ (u*H-a)/(2*cushion u H B) from min_le_right _ _)
    linarith only [ha,hx]
  have hlim := tendsto_const_nhds (x:=u*H - δ*cushion u H B) |>.sub
    ((err_limit B (scale B L) L s).const_mul (3+u))
  rw [mul_zero,sub_zero] at hlim
  refine ⟨δ,L,h,?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds ht)] with γ he
  intro η z M
  have hl := h.pos
  have hj := J1_pos hs
  exact (le_of_lt he).trans (uniform_score M hu hH hδ (by unfold err scale;positivity))

end Planar.LB.Patch

namespace Planar.LB
open Patch

theorem Prices.global {s c u H : ℝ} (hs : 0<1+2*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hu : 0<u) (hH : 0<H) (h : Prices s c u H) : GlobalBound s c u H := by
  letI : SFinite pos := by unfold pos JW.pos; infer_instance
  intro B hB a ha
  obtain ⟨δ,L,hL,hw⟩ := Patch.choose hs hu hH hB ha
  filter_upwards [self_mem_nhdsWithin,hw,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with γ hg he h1
  intro η z F M hF h₀ hi
  have hk : Integrable (Patch.profile s c u γ η z F) := hi.integral_prod_right
  have hm := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  exact (he η z M).trans ((Patch.total hF h₀ hs hg (show γ < 1 from h1).le
    (Ioo_subset_Icc_self hc) M hB h hL hk).trans_eq hm)

end Planar.LB
