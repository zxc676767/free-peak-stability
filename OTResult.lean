import OTOuter
import OTBudget
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical RealInnerProductSpace Pointwise
namespace Planar.OT
open OP
open Dimension JS JGTV ND Ref
variable {n m : ℕ} {s u v y a t c E : ℝ}
  {f : Space n → ℝ}

open LU
variable {F : ℕ → Space (m+2) → ℝ} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}
  {K : Set (Space (m+2))} {C : ℕ → Set (Space (m+2))}
  {g : NJ.Dir (m+2) → ℝ}

variable {x b d : ℝ}


theorem all_bills
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E)
    (hL : ∀ y∈Ioo (0:ℝ) u, RadiusAt s u v y (alpha s y v 0 u) E F)
    (hR : ∀ y>v, RadiusAt s u v y
      ((T s v-T s u)/(T s y-T s u)*T s y/T s v) E F)
    (hy : 0<y) : Lower (fun j => bills s u v (F j) y) (sharpWeight m s u v y*E) := by
  have hn : 0<m+2 := by omega
  by_cases hu : y=u ∨ y=v
  · have h₀ : q u v y=0 := by rcases hu with rfl|rfl <;> simp [q]
    simp only [sharpWeight,h₀,abs_zero,mul_zero,zero_mul]
    intro a ha
    filter_upwards [hf.eventually (near_data _ _)] with j hj
    exact ha.trans_le (bills_nn hj.2 _ _ _)
  obtain ⟨hu',hv'⟩ := not_or.mp hu
  have hl : Lower (fun j => OP.rate s u v (F j) y)
      (OP.amplitude m s u v*sharpCap s u v y*E) := by
    rcases lt_or_gt_of_ne hu' with h₁ | h₁
    · exact from_radius hs h hf hy (hL y ⟨hy,h₁⟩) (exterior_left h hy h₁)
    rcases lt_or_gt_of_ne hv' with h₂ | h₂
    · rw [cap_inside (show y∈Icc u v from ⟨h₁.le,h₂.le⟩)]
      exact middle_rate hs h hf he hal ((OQ.finite_iff hal.body (OQ.good_two hal.square)).mp hE)
        ⟨h₁,h₂⟩
    exact from_radius hs h hf hy (hR y h₂) (exterior_right h h₂)
  have hl' := hl.scale ((OP.rate_limit hn hs h hy).comp hf)
    (conversion_pos hn hs hy hu' hv')
  rw [sharp_as_rate m s u v hy,mul_assoc]
  refine hl'.raise (Eventually.of_forall fun j => ?_)
  rw [rate_identity]
  exact le_rfl

/-- Once the exterior radii satisfy the two pointwise contraction
estimates, the exact coefficient and its saturation test follow. -/
theorem boundary_budget
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned K
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      C (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hE : OQ.FiniteTest K 0 2 g E)
    (hL : ∀ y∈Ioo (0:ℝ) u, RadiusAt s u v y (alpha s y v 0 u) E F)
    (hR : ∀ y>v, RadiusAt s u v y
      ((T s v-T s u)/(T s y-T s u)*T s y/T s v) E F) (hE' : 0≤E) :
    4*(T s u*T s v/(T s v-T s u))^2*E≤1 ∧
    (4*(T s u*T s v/(T s v-T s u))^2*E=1 ↔
      Tendsto (fun j => ∫ y in Ioi (0:ℝ), |bills s u v (F j) y-sharpWeight m s u v y*E|)
        atTop (𝓝 0) ∧ Tendsto (fun j => offsetCost s u v (F j)) atTop (𝓝 0)) := by
  have hl (y : ℝ) (hy : 0<y) := all_bills hs h hf he hal hE hL hR hy
  exact ⟨(sharp_budget hs h hf hE' hl).1,sharp_saturation hs h hf hE' hl⟩

end Planar.OT