import BEVBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEV
open Dimension ND NP NJ OP
variable {n : ℕ} {K : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}

/-- Convert a weighted radial observable depending only on the normal
to its exact sum over facets, using the first variation on test bodies. -/
theorem integral (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m)
    (g : Dir (n+2) → ℝ) (a : ι → ℝ)
    (hg : ∀ ω i, nu K 0 ω = l i → g ω = power K ω*a i) :
    (∫ ω, g ω ∂σ (n+2)) = ∑ i, m i*a i := by
  choose B r hB hr he using isolate hk hf
  let U (i : ι) (ω : Dir (n+2)) := power K ω * BBC.trace K K (B i) ω
  have hu (i : ι) : Integrable (U i) (σ (n+2)) :=
    BET.avg_int hk hi (BBC.square hk hi hk (hB i))
  have hw (i : ι) : (∫ ω, U i ω ∂σ (n+2)) = m i*r i := by
    unfold U
    rw [←BBC.first_integral hk hi hk (hB i), BEM.lin_diff hk hk (hB i),
      BEM.facets hk hf (hB i), BEM.facets hk hf hk, ←Finset.sum_sub_distrib]
    simp only [←mul_sub,he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have heq : g =ᵐ[σ (n+2)] fun ω => ∑ i, (a i/r i)*U i ω := by
    filter_upwards [normal hk hi hf] with ω hω
    obtain ⟨j,hj⟩ := hω
    rw [hg ω j hj,Finset.sum_eq_single j]
    · simp only [U,BBC.trace,hj,he,if_true]
      have hr' := (hr j).ne'
      field_simp
      ring
    · intro i _ hij
      simp only [U,BBC.trace,hj,he,if_neg (Ne.symm hij),mul_zero]
    · simp
  rw [integral_congr_ae heq,integral_finset_sum _ (fun i _ => (hu i).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,hw]
  have hr' := (hr i).ne'
  field_simp
  ring

end Planar.BEV
