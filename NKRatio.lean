import NKWall

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

open JS JGTV

def wallRate (s u m y C : ℝ) :=
  ((1+(1+2*s)*C) / (m+C)) * T s y / width s u y C

theorem width_limit (hu : 0<u) (hy : 0<y) (s : ℝ) :
    width s u y 0 = Real.sqrt (V₀ u) * T s y := by
  rw [width,mul_zero,zero_mul,add_zero,Real.sqrt_mul (vol_pos hu).le,Real.sqrt_sq (T_pos s hy).le]

theorem wallRate_limit (hu : 0<u) (hm : 0<m) (hy : 0<y) (s : ℝ) :
    Tendsto (wallRate s u m y) (𝓝 0) (𝓝 (1/(m * Real.sqrt (V₀ u)))) := by
  have h₁ := Real.sqrt_pos.mpr (vol_pos hu)
  have h₂ := T_pos s hy
  have h₃ : ContinuousAt (wallRate s u m y) 0 := by
    unfold wallRate
    apply ContinuousAt.div
    · fun_prop (disch := simp [hm.ne'])
    · unfold width
      fun_prop
    exact (show width s u y 0 ≠ 0 from by rw [width_limit hu hy];positivity)
  have he : wallRate s u m y 0 = 1/(m * Real.sqrt (V₀ u)) := by
    rw [wallRate,width_limit hu hy]
    field_simp
    ring
  rw [← he]
  exact h₃.tendsto

theorem wall_tends (hs : 0<1+2*s) (hu : 0<u) (hm : 0<m)
    (ha : 0<a) (hb : a<b) (hy : y=a ∨ y=b) :
    Tendsto (fun ε => wall (H s a b (shiftLaw s u (shiftC s u ε) m) 0 y) /
      Real.sqrt ε) (𝓝[>] 0) (𝓝 (1/(m*Real.sqrt (V₀ u)))) := by
  have hy' : 0<y := hy.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ ha.trans hb)
  refine ((wallRate_limit hu hm hy' s).comp
    ((shiftC_limit hs hu).mono_right nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [under_budget hs hu] with ε he
  let C := shiftC s u ε
  have hC : 0<C := div_pos he.2.1 (by positivity)
  have hγ : (1+u)*C = chooseγ s u ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hv,hr⟩ := scaled_gap hs hu hm hC
  rw [hγ] at hv
  rw [hv,he.2.2.2] at hr
  have hw := (anchor_width hs hu hC ha hb hy).1
  change wallRate s u m y C = wall (H s a b (shiftLaw s u C m) 0 y) / Real.sqrt ε
  rw [hr,(wall_shift hs hu hm hC ha hb hy).2,angle,wallRate]
  field_simp
  ring

end Planar.NK
