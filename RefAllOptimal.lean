import RefAllSharp
import RefAllDomain
import Remark83

/-! Exact universal exponent range and attained maximum for the
centered exponential moment of Euclidean information. -/
noncomputable section
open MeasureTheory Set
namespace Planar.Ref
open Dimension Center ND
variable {n : ℕ} {s α : ℝ}

def test (f : Space n → ℝ) (α : ℝ) (x : Space n) :=
  Real.exp (α*(information f x-∫ y, information f y ∂sampling f))

theorem example_domain (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    Integrable (test (exampleLaw n s) α) (sampling (exampleLaw n s)) ↔
      α < min (1+s) (1+(n:ℝ)*s) := by
  let φ := fun t : ℝ => Real.exp (α*(t-mu n s))
  have hm : Measurable φ := by unfold φ; fun_prop
  have he : test (exampleLaw n s) α = φ ∘ information (exampleLaw n s) := by
    ext x; rw [test,cone_mean hn hs]; rfl
  rw [he]
  unfold exampleLaw
  rw [← integrable_map_measure hm.aestronglyMeasurable (cone_meas _ _ _).aemeasurable,
    cone_map hn hs,integrable_map_measure hm.aestronglyMeasurable
      (W_measurable _ _).aemeasurable]
  exact all_domain hn hs

theorem universal_domain (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∀ f : Space n → ℝ, Law s f → Integrable (test f α) (sampling f)) ↔
      α < min (1+s) (1+(n:ℝ)*s) :=
  ⟨fun h => (example_domain hn hs).mp (h _ (cone_law hn hs)),
    fun ha _ h => (h.exponential hn hs ha).1⟩

theorem all_maximum (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    IsGreatest {v : ℝ | ∃ f : Space n → ℝ, Law s f ∧
      (∫ x, test f α x ∂sampling f) = v}
      (Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α)) := by
  refine ⟨⟨exampleLaw n s,cone_law hn hs,cone_sharp hn hs ha⟩,?_⟩
  rintro _ ⟨f,h,rfl⟩
  exact (h.exponential hn hs ha).2

theorem example_density (hn : 0 < n) (hs : 0 < s) :
    Dimension.Density s (exampleLaw n s) := by
  have h := cone_law hn (show 0 < 1+(n:ℝ)*s by positivity)
  exact ⟨h.nonneg,h.integrable,h.mass,h.usc,h.shape.1 hs⟩

theorem sharp83 (hn : 0 < n) (hs : 0 < s) :
    let f := exampleLaw n s
    Dimension.Density s f ∧
    (∀ α : ℝ, Integrable (test f α) (sampling f) ↔ α < 1+s) ∧
    ((∀ g : Space n → ℝ, Dimension.Density s g → Integrable (test g α) (sampling g))
      ↔ α < 1+s) ∧
    (α < 1+s → IsGreatest {v : ℝ | ∃ g : Space n → ℝ, Dimension.Density s g ∧
      (∫ x, test g α x ∂sampling g) = v}
      (Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α))) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1+s ≤ 1+(n:ℝ)*s := by nlinarith
  have hs' : 0 < 1+(n:ℝ)*s := by positivity
  have hm (a : ℝ) : Integrable (test (exampleLaw n s) a) (sampling (exampleLaw n s)) ↔
      a < 1+s := by rw [example_domain hn hs',min_eq_left hl]
  refine ⟨example_density hn hs, hm, ⟨fun h => (hm α).mp (h _ (example_density hn hs)),
    fun ha _ h => (h.remark83 hn hs ha).1⟩, fun ha => ?_⟩
  refine ⟨⟨exampleLaw n s,example_density hn hs,cone_sharp hn hs' (lt_min ha (ha.trans_le hl))⟩,?_⟩
  rintro _ ⟨g,h,rfl⟩
  exact (h.remark83 hn hs ha).2

end Planar.Ref
