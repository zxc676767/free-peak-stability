import BCEClock
import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCE
open BCT BCL YH ICZ
variable {n : ℕ} {s : ℝ} {ι : Type*} [Fintype ι]

theorem negative_limits (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (u : ℝ) :
    Tendsto (fun c => negPrice n s c u) (𝓝[>] (-1:ℝ)) (𝓝 0) ∧
    Tendsto (fun c => negPrice n s c u) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  by_cases hu : u=0
  · obtain ⟨h₀,h₁⟩ := price_limits (by omega) (reduced_pos hn hs)
    simpa only [negPrice,if_pos hu,priceStar,mul_zero] using
      And.intro (h₀.const_mul (factor n s)) (h₁.const_mul (factor n s))
  simpa only [negPrice,if_neg hu] using price_limits (by omega) hs

/-- The finite-facet game vanishes at both endpoint parameters.
Neither positivity of the masses nor balance of the residual is needed. -/
theorem endpoints (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (h m y : ι → ℝ) :
    Tendsto (fun c => game n s h m c y) (𝓝[>] (-1:ℝ)) (𝓝 0) ∧
    Tendsto (fun c => game n s h m c y) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have aux (L : Filter ℝ) (hp : Tendsto (fun c => price (n+1) s (-c)) L (𝓝 0))
      (hq : ∀ i, Tendsto (fun c => negPrice (n+1) s c (h i)) L (𝓝 0)) :
      Tendsto (fun c => game n s h m c y) L (𝓝 0) := by
    have hl := tendsto_finset_sum Finset.univ (fun i _ =>
      ((hp.const_mul (max (y i) 0)).add ((hq i).const_mul (max (-(y i)) 0))).const_mul (m i))
    simpa only [mul_zero,zero_add,Finset.sum_const_zero,game,cost,charge] using hl
  obtain ⟨h₀,h₁⟩ := price_limits (by omega) hs
  exact ⟨aux _ (h₁.comp tendsto_neg_nhdsGT_neg)
      (fun i => (negative_limits hn hs (h i)).1),
    aux _ (h₀.comp tendsto_neg_nhdsLT) (fun i => (negative_limits hn hs (h i)).2)⟩

end Planar.BCE
