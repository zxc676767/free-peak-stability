import VSup
import VFResult
import VCResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


/-- The common-peak stability limit for any nonempty set of allowed positive peaks. -/
theorem sharp (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (P : ℝ → Prop)
    (hm : 0 < m) (hp : P m) :
    Tendsto (fun ε => modulus n s ε P / root n ε) (𝓝[>] 0) (𝓝 (constant n s)) :=
  modulus_limit_of hn hs (flat_limit hn hs) (comparison_all hn hs) P hm hp

theorem stability (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    0 < coeff n s ∧
    IsGreatest (ref n s '' Ioi 0) (peak n s) ∧
    (∀ f : Space n → ℝ, Law s f → BL.variance f ≤ sigma2 n s ∧
      (BL.variance f = sigma2 n s ↔
        ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * moment n (T s) 0 = 1 ∧
          f = TD.gauge s (M f) K z)) ∧
    Tendsto (fun ε => modulus n s ε (fun _ => True) / root n ε)
      (𝓝[>] 0) (𝓝 (constant n s)) ∧
    ∀ m > 0, Tendsto (fun ε => modulus n s ε (fun p => p=m) / root n ε)
      (𝓝[>] 0) (𝓝 (constant n s)) := by
  refine ⟨coeff_pos hn hs,⟨⟨_,TS.center_pos hn hs,rfl⟩,?_⟩,fun _ hf => exact_gauge hf hn hs,
    sharp hn hs _ one_pos trivial,fun _ hm => sharp hn hs _ hm rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  exact peak_bound hn hs hy

theorem sharp_witness (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (hc : c < constant n s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧
      errorV s f = ε ∧ c < TD.dist s f / root n ε :=
  realizing hn hs (flat_limit hn hs) hm hc

theorem no_smaller (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hm : 0 < m)
    (hc : c < constant n s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Space n → ℝ, Law s f ∧ M f = m ∧ errorV s f ∈ Ioo 0 δ ∧
      c * root n (errorV s f) < TD.dist s f := by
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,⟨f,hf,hM,he,hh⟩,h₁,h₂⟩ := ((sharp_witness hn hs hm hc).and
    (hw.and (mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hδ)))).exists
  exact ⟨f,hf,hM,he.symm ▸ (show ε ∈ Ioo 0 δ from ⟨h₁,h₂⟩),
    by rw [he];exact (lt_div_iff₀ (root_pos n h₁)).mp hh⟩

end Planar.V
