import XYBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XY
open Dimension ND Ref BP BL PR LB
variable {s y t c u v r : ℝ} {U V : ℝ → ℝ}
attribute [local instance] LB.unit_prob

def cutW (s y t : ℝ) := T s y / T s t

theorem radial (hs : 0<1+2*s) (hy : 0<y) (ht : 0<t) :
    (∫ r, {z | hW s y < W s z}.indicator (fun _ => (1:ℝ)) (r,t) ∂unit) =
      (Ioi y).indicator (fun x => 1-cutW s y x) t ∧
    (∫ r, {z | hW s y < W s z}.indicator (W s) (r,t) ∂unit) =
      (Ioi y).indicator (fun x => (1-(cutW s y x)^2)*Z s x) t := by
  have hx := T_pos s ht
  let a := cutW s y t
  have ha : 0<a := div_pos (T_pos s hy) hx
  have hh (r : ℝ) : hW s y < W s (r,t) ↔ a < r := by
    rw [show a = T s y / T s t by rfl,div_lt_iff₀ hx]
    conv_rhs => rw [← mul_lt_mul_iff_of_pos_left hs]
    change (1+2*s)*T s y < 2*r*((1+2*s)/2*T s t) ↔ _
    constructor <;> intro h <;> linarith only [h]
  have eq (f : ℝ × ℝ → ℝ) :
      (∫ r, {z | hW s y < W s z}.indicator f (r,t) ∂unit) =
      ∫ r in Ioc a 1, f (r,t) := by
    have he (r : ℝ) : {z | hW s y < W s z}.indicator f (r,t) =
        (Ioi a).indicator (fun r => f (r,t)) r := by
      simp only [indicator,mem_setOf_eq,mem_Ioi,hh]
    have hi : Ioc (0:ℝ) 1 ∩ Ioi a = Ioc a 1 := by
      ext r
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨ha.trans h.1,h.2⟩,h.1⟩⟩
    simp_rw [he]
    rw [unit,JW.unit,setIntegral_indicator measurableSet_Ioi,hi]
  rw [eq,eq]
  have he : a<1 ↔ y<t := (div_lt_one hx).trans (T_strict s).lt_iff_lt
  by_cases h : y<t
  · have h₁ := (he.mpr h).le
    rw [indicator_of_mem (show t∈Ioi y from h),indicator_of_mem (show t∈Ioi y from h),
      setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₁),smul_eq_mul,mul_one]
    refine ⟨rfl,?_⟩
    change (∫ r in Ioc a 1, 2*r*Z s t) = (1-a^2)*Z s t
    rw [integral_mul_const,integral_const_mul,← intervalIntegral.integral_of_le h₁,integral_id]
    ring
  have h₁ : 1≤a := le_of_not_gt (mt he.mp h)
  rw [indicator_of_not_mem (show t∉Ioi y from h),indicator_of_not_mem (show t∉Ioi y from h),
    Ioc_eq_empty_of_le h₁]
  simp

theorem tailW_integrands (hs : 0<1+2*s) (hy : 0<y) :
    (∫ _ in {z | hW s y < W s z}, (1:ℝ) ∂unit.prod (ν s)) =
      (∫ t in Ioi y, 1-cutW s y t ∂ν s) ∧
    (∫ z in {z | hW s y < W s z}, W s z ∂unit.prod (ν s)) =
      (∫ t in Ioi y, (1-(cutW s y t)^2)*Z s t ∂ν s) := by
  letI := ν_prob hs
  have hm := measurableSet_lt (measurable_const (a:=hW s y)) (W_meas s)
  constructor
  · rw [← integral_indicator hm,integral_prod_symm _ ((integrable_const _).indicator hm),
      ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae ((show ∀ᵐ t ∂ν s, 0<t from
      ν_ae (ae_restrict_mem measurableSet_Ioi)).mono fun t ht => (radial hs hy ht).1)
  rw [← integral_indicator hm,integral_prod_symm _ ((W_int hs).indicator hm),
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae ((show ∀ᵐ t ∂ν s, 0<t from
    ν_ae (ae_restrict_mem measurableSet_Ioi)).mono fun t ht => (radial hs hy ht).2)

end Planar.XY
