import QEMotion
import HBInvert
import LUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QE
open Dimension ND NP NJ OQ OR
variable {n m : ℕ} {A : ℝ → Space n → ℝ} {s c L a q : ℝ}

/-- A bad budget arbitrarily close to zero tests any fixed density
family with enough room in its quadratic energy. -/
theorem select_bad (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ha : 0<a) (hL : 0<L)
    (hf : ∀ t>0, Law s (A t))
    (ht : Tendsto (fun t => V.errorV s (A t)/t^2) (𝓝[>] 0) (𝓝 q))
    (hq : q/a^2<L)
    (hb : ∃ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus n s ε /Real.sqrt ε < c/Real.sqrt L) :
    ∃ t∈Ioc 0 a, FP.dist s (A t) < c*(t*a) := by
  let f := fun ε : ℝ => Real.sqrt ε / (Real.sqrt L * a)
  have hr := Real.sqrt_pos.mpr hL
  have hp := mul_pos hr ha
  have hv : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [f] using hi.sqrt.div_const (Real.sqrt L*a)
  have hu : Tendsto f (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,eventually_mem_nhdsWithin.mono fun ε hε =>
      div_pos (Real.sqrt_pos.mpr hε) hp⟩
  have hq' := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hq
  obtain ⟨ε,hε,hz,he,hv'⟩ := (hb.and_eventually (eventually_mem_nhdsWithin.and
    ((hv.eventually_lt_const ha).and ((ht.comp hu).eventually_lt_const hq')))).exists
  have hz' : 0<ε := hz
  have ht' := Real.sqrt_pos.mpr hz'
  have h₀ : 0<f ε := div_pos ht' hp
  have ht₀ : V.errorV s (A (f ε)) ≤ ε := by
    refine ((div_lt_iff₀ (sq_pos_of_pos h₀)).mp hv').le.trans_eq ?_
    unfold f
    rw [div_pow,mul_pow,Real.sq_sqrt hz'.le,Real.sq_sqrt hL.le]
    field_simp
  refine ⟨f ε,⟨h₀,he.le⟩, (HB.modulus_le hn hs (hf _ h₀) ht₀).trans_lt ?_⟩
  refine ((div_lt_iff₀ ht').mp hε).trans_eq ?_
  unfold f
  field_simp
  ring

end Planar.QE
