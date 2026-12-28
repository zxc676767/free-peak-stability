import KMAggregate
import KMBottom
import KMTop
import KSResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {r t u v L d c B D γ β : ℝ} {F : Set E} {p : ℝ → E}

variable {η ρ α δ : ℝ} {z : E} {i j : Face}
local instance : IsFiniteMeasure unit := by unfold unit; infer_instance
local instance : SFinite pos := by unfold pos; infer_instance

theorem zone_bound (hF : PR.Solid F) (h₀ : 0 ∈ F) (hg : 0 < γ) (M : Bounded B η z)
    (hi : Integrable (H γ η z F)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ha : 0 < α-6*δ) (hb : α < 1) (i : Face) :
    coef i α δ * (priceAt i * rate i η z - penalty B (scale B δ) δ γ)
      ≤ ∫ x in zone i, H γ η z F x := by
  rcases i with ⟨b,l⟩
  cases b
  · exact bottom_average hF h₀ hg M hi hd hd' ha hb l
  have h := top_average (l:=l) hF.compact hg M hi (prices_ok l).1 hd hd' α
  simp only [coef,reduce,if_true,one_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (_ - _),mul_comm _ (2*δ)]
  exact h

/-- The six local estimates give the global signed variation bound uniformly
over all comparison bodies, with no regularity hypotheses on their faces. -/
theorem global_bound : GlobalBound := by
  intro B hB a ha
  obtain ⟨α,δ,hd,hd',hu,hv,hs⟩ := aggregate hB ha
  filter_upwards [self_mem_nhdsWithin,hs] with γ hg hh
  intro η z F M hF h₀ hi
  have hk : Integrable (H γ η z F) := hi.integral_prod_right
  have he := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  refine (hh η z M).trans ((Finset.sum_le_sum
    (fun i _ => zone_bound hF h₀ hg M hk hd hd' hu hv i)).trans ?_)
  exact (zones hk (fun x => (H_bounds hF.compact hg η z x).1)).trans_eq he

/-- Strict comparison, stated for the true optimal free-peak modulus. -/
theorem three_strict :
    ((261356/1000000 : ℝ) : EReal) <
      liminf (fun ε => ((FP.modulus 3 0 ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) :=
  global_bound.strict_liminf

theorem three_uniform :
    ∃ b : ℝ, 261356/1000000 < b ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), b < FP.modulus 3 0 ε/Real.sqrt ε :=
  global_bound.uniform_improvement

theorem three_exact_lower :
    ((numerator/Real.sqrt energy : ℝ) : EReal) ≤
      liminf (fun ε => ((FP.modulus 3 0 ε/Real.sqrt ε : ℝ) : EReal)) (𝓝[>] (0:ℝ)) :=
  global_bound.liminf_lower
end Planar.JW.Patch
