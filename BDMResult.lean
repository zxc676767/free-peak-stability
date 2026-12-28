import BDMUniform
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDM
open Dimension HG
variable {n : ℕ} {u v w A B C d β r : ℝ} {K P Q U : Set (Space n)}
  {x a : Space n}

/-- Uniform integrable domination for every height and every sufficiently
small positive step, including translated trials with a negative offset. -/
theorem dominate (hn : 1<n) (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P)
    (β : ℝ) (x : Space n) {W : ℝ → Set (Space n)} {C : ℝ}
    (hw : ∀ᶠ d in 𝓝[>] (0:ℝ), PR.Solid (W d) ∧ 0∈W d ∧ delta K (W d) ≤ C*d) :
    ∃ M : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u>0,
      delta (u • K+d • P) (BDD.shell (W d) (d • x) (u+β*d)) ≤ M*d*(u+1)^n := by
  obtain ⟨A,hA,a,ha⟩ := enclose hk hz hp β x
  have ht : Tendsto (fun d => (A+|β|)*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h₀.const_mul (A+|β|)
  refine ⟨2*n*(A+|β|)*volume.real K+|C|,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin,ht.eventually_lt_const zero_lt_one] with d hj hd hd'
  intro u hu
  have hd₀ : 0<d := hd
  have hr : u+β*d≤u+1 := by
    have hb : β≤A+|β| := (le_abs_self _).trans (le_add_of_nonneg_left hA.le)
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hb hd₀.le).trans hd'.le)
  have h₁ := uniform (by omega) hk hp hA ha hu hd₀ hd'.le
  have h₂ := compare_shell hj.2.2 hd₀ hu hr (d • x)
  have h₃ := delta_triangle ((hk.compact.smul u).add (hp.compact.smul d))
    (compact_shell hk (d • x) (u+β*d)) (compact_shell hj.1 (d • x) (u+β*d))
  exact (h₃.trans (add_le_add h₁ h₂)).trans_eq (by ring)

end Planar.BDM
