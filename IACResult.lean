import IACMass
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.IAC
open Dimension ND NP NJ OP OT OQ BL HG QA
variable {n : ℕ} {C T K : Set (Space n)} {x : Space n} {δ ε M : ℝ}
  {S H : ℕ → Set (Space n)} {d : ℕ → ℝ} {Z : ℕ → Space n}
  {F : Dir n → ℝ} {ω : Dir n} {p : Dual n}

/-- Vanishing integrated violation and the one signed volume expansion suffice to
adjoin a point at negligible cost. The limiting point need only belong to K. -/
theorem adjoin_limit [Nontrivial (Space n)] (hn : 0<n)
    (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j))
    (hS : Near K S) (hH : Near K H) (hd : ∀ j, 0<d j)
    (hx : x∈K) (hZ : Tendsto Z atTop (𝓝 x))
    {f : ℕ → Dir n → ℝ} {A : ℝ}
    (hf : ∀ᶠ j in atTop, MemLp (f j) 2 (σ n) ∧ (∫ ω, |f j ω| ∂σ n)≤A)
    (hb : ∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, supVal (H j) (nu (S j) 0 ω) ≤ 1+d j*f j ω)
    (hv : ∀ᶠ j in atTop, Integrable (violation (S j) (Z j) (d j) (f j)) (σ n))
    (h₁ : Tendsto (fun j => defect K (S j) (H j) (d j) (f j)) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => ∫ ω, violation (S j) (Z j) (d j) (f j) ω ∂σ n) atTop (𝓝 0)) :
    Tendsto (fun j => volume.real (adjoin (H j) (Z j) \ H j)/d j) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := controlled hn hk hi hs (fun j => solid (hh j) (Z j)) hS
    (near_upper hk hh hx hH hZ)
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hca : Continuous (fun ε : ℝ => ε*A) := by fun_prop
  have hε : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*A<(n:ℝ)*e :=
    hca.continuousWithinAt.tendsto.eventually_lt_const (by simpa using mul_pos hn' he)
  obtain ⟨ε,hε₁,hε₂⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and hε).exists
  have h₃ := ((h₁.const_mul (n:ℝ)).add_const (ε*A)).add (h₂.const_mul M)
  rw [mul_zero,zero_add,mul_zero,add_zero] at h₃
  obtain ⟨_,_,hss⟩ := PC.inner hk hi hs hS
  obtain ⟨_,_,hhh⟩ := PC.inner hk hi hh hH
  filter_upwards [hss,hhh,hM ε hε₁,hf,hb,hv,h₃.eventually_lt_const hε₂]
    with j ha hb' hc hfj hbj hvj htj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg measureReal_nonneg (hd j).le)]
  refine lt_of_mul_lt_mul_left ?_ hn'.le
  have hj := mass_bound hn hk hi (hs j) ha.1 (hh j) hb'.1 (hd j) hc.1 hbj hfj.1 hvj
  exact (hj.trans (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left hfj.2
    hε₁.le) _) _)).trans_lt htj

end Planar.IAC
