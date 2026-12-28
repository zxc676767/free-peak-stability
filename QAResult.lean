import QAIntegral

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QA
open Dimension NP NJ OP OT OQ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)}
  {F : Dir n → ℝ} {d : ℕ → ℝ}

private theorem centers (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hS : Near K S) :
    ∀ᶠ j in atTop, 0∈interior (S j) :=
  (MD.inside hk.compact hk.nonempty hs hS isCompact_singleton (singleton_subset_iff.mpr hz)).mono
    fun _ hj => hj (mem_singleton 0)

/-- Support traces tested at both endpoints determine the first variation of
the radial volume density in L¹. The positive scales may be arbitrary. -/
theorem radial_limit [Nontrivial (Space n)] (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j))
    (hS : Near K S) (hH : Near K H) (hd : ∀ j, 0<d j) (hf : Good 2 F)
    (ht : Tendsto (fun j => error 2 (S j) (H j) (S j) 0 (d j) F) atTop (𝓝 0))
    (ht' : Tendsto (fun j => error 2 (H j) (H j) (S j) 0 (d j) F) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, |(power (S j) ω-power (H j) ω)/d j-(n:ℝ)*power K ω*F ω| ∂σ n)
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := controlled hn hk hz hs hh hS hH
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let A := ∫ ω, (1+|F ω|)^2 ∂σ n
  have hc : Continuous (fun ε : ℝ => ε*A) := by fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*A<e :=
    hc.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and h₁).exists
  have h₂ := ((ht.add ht').const_mul (M^2/ε)).const_add (ε*A)
  rw [zero_add,mul_zero,add_zero] at h₂
  filter_upwards [centers hk hz hs hS,centers hk hz hh hH,hM ε hε,
    h₂.eventually_lt_const hε'] with j hj hj' hc' htj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (error_integral (hs j) hj (hh j) hj' (hd j) hε hc'.1 hc'.2 hf).trans_lt htj

end Planar.QA
