import KMBudget
import KMCoef

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JW.Patch
open Dimension ND Ref BP BL PR Warp
variable {α δ B γ η : ℝ} {z : E}

theorem budget_event {D : Type*} {f : Filter D} {w : Face → ℝ} {p a : ℝ}
    {u : D → Face → ℝ} {v : D → ℝ}
    (hw : Tendsto u f (𝓝 w)) (hp : Tendsto v f (𝓝 p))
    (ha : budget B w p < a) :
    ∀ᶠ x in f, budget B (u x) (v x) < a :=
  ((budget_cont B).continuousAt.tendsto.comp (hw.prodMk_nhds hp)).eventually
    (eventually_lt_nhds ha)

/-- Choose the truncation, then the prism height, independently of the bounded
peak and center parameters. The penalty is sent to zero only after both choices. -/
theorem aggregate {B a : ℝ} (_hB : 0<B) (ha : a < 6*Warp.V*numerator) :
    ∃ α δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α-6*δ ∧ α < 1 ∧
      ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ η z, Bounded B η z →
        a ≤ ∑ i : Face, coef i α δ * (priceAt i * rate i η z - penalty B (scale B δ) δ γ) := by
  have hu : budget B (adjusted 1) 0 < 6*Warp.V*numerator-a := by
    rw [adjusted_one,budget_zero]
    linarith only [ha]
  have h₁ := budget_event (adjusted_cont.continuousWithinAt (x:=1) (s:=Iio 1)).tendsto
    tendsto_const_nhds hu
  obtain ⟨α,hα,h₁⟩ := ((show ∀ᶠ α in 𝓝[<] (1:ℝ), α ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsLT zero_lt_one).and h₁).exists
  have h₂ := budget_event (coef_limit hα.1 hα.2) tendsto_const_nhds h₁
  have hx : 0 < min (1:ℝ) (α/6) := lt_min zero_lt_one (by linarith only [hα.1])
  obtain ⟨δ,hδ,h₂⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo (0:ℝ) (min 1 (α/6)) from
    Ioo_mem_nhdsGT hx).and h₂).exists
  obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ.2
  refine ⟨α,δ,hδ.1,hδ₁.le,by linarith only [hδ₂],hα.2,?_⟩
  have h₃ := budget_event tendsto_const_nhds (penalty_limit B δ) h₂
  filter_upwards [h₃] with γ hγ
  intro η z hm
  refine le_trans ?_ (budget_total hm (fun i => coef i α δ) _)
  linarith only [hγ]

end Planar.JW.Patch
