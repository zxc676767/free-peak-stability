import MHSurface

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
attribute [local instance] LB.unit_prob

/-- A centered, balanced multiplier on a chosen surface. The extra
lower bound is imposed only at positive support. -/
structure Multiplier (K : Set (Space 2)) (e : KG.E ≃L[ℝ] Space 2)
    (M : LP.Data LP.base) (β : LP.Index → ℝ) (U W : ℝ → ℝ) (c : ℝ) : Prop where
  hz : (0:Space 2) ∈ K
  he : MeasurePreserving e volume volume
  hM : M.surface e K
  hc : c ∈ Ioo (-1:ℝ) 1
  ha : AEStronglyMeasurable β LP.base
  hb : ∀ᵐ ω ∂LP.base, β ω ∈ Icc (-W (-c)) (U c)
  hbal : M.balanced β
  hmean : (∫ ω, β ω*M.obs (e ⁻¹' K) ω ∂LP.base) = 0
  hcontact : ∀ᵐ ω ∂LP.base, 0 < M.obs (e ⁻¹' K) ω → -U (-c) ≤ β ω

variable {s u v : ℝ} {U W : ℝ → ℝ}
  {f : ℕ → Space 2 → ℝ} {z : ℕ → Space 2}
  {e : ℕ → KG.E ≃L[ℝ] Space 2} {M : ℕ → LP.Data LP.base}
  {β : ℕ → LP.Index → ℝ} {c : ℕ → ℝ}

/-- Choose the two summands for an eventually admissible moving
multiplier. All levels, shifts, tilts and surface data may vary. -/
theorem moving_pairing (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W)
    (hf : Tendsto f atTop (near 2 s))
    (hm : ∀ᶠ i in atTop, Multiplier (H s u v (f i) (z i) v)
      (e i) (M i) (β i) U W (c i)) :
    ∃ P J : ℕ → Set (Space 2), ∀ᶠ i in atTop,
      let K := H s u v (f i) (z i) v
      let B := H s u v (f i) (z i) u
      Test K (P i) (J i) U W (c i) ∧
        (∫ ω, β i ω*(M i).obs (e i ⁻¹' B) ω ∂LP.base)/2 =
          U (c i)*(mixed B K-mixed K K)-(mixed B (P i)-mixed K (P i)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf.eventually (surface_test hs h hu)).and hm)
  have hz (i : ℕ) (hi : N ≤ i) : z i ∈ BP.K s (f i) (Ref.T s v) := by
    simpa only [H,HG.body,mem_setOf_eq,smul_zero,add_zero] using (hN i hi).2.hz
  choose! P J hpair using fun i hi =>
    let m := (hN i hi).2
    (hN i hi).1 (z i) (hz i hi) (e i) m.he (M i) m.hM (c i) m.hc
      (β i) m.ha m.hb m.hbal m.hmean m.hcontact
  refine ⟨P,J,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  exact ⟨(hpair i hi).1,(hpair i hi).2.2.2⟩

end Planar.LX
