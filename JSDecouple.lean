import JSSeparation

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- In every dimension at least two, exact common-peak maximizers are
asymptotically negligible for the free-peak optimization problem. -/
theorem decoupling (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (P : ℝ → Prop) (m : ℝ), 0<m → P m →
      ∀ f : Space n → ℝ, Law s f → V.errorV s f ≤ ε →
      TD.dist s f = V.modulus n s ε P → FP.dist s f < δ*FP.modulus n s ε := by
  obtain ⟨B,hB,hb⟩ := HI.sharp_lower hn hs
  let A := ((1 / moment n (T s) 0) / ((n:ℝ)+1)) / V.coeff n s + 1
  have hs' := separation (by omega : 0<n) hs (A:=A) (lt_add_one _)
  have ht : Tendsto (fun x => A*Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).sqrt.const_mul A)
  filter_upwards [hs',hb,ht.eventually (eventually_lt_nhds (mul_pos hd hB)),
    self_mem_nhdsWithin] with ε h hu hε he
  intro P m hm hp f hf hv hh
  have h₁ := mul_le_mul_of_nonneg_right (le_of_lt hε) (Real.sqrt_nonneg ε)
  rw [mul_assoc,← sq,Real.sq_sqrt (show 0<ε from he).le,mul_assoc] at h₁
  exact (h P m hm hp f hf hv hh).2.trans_le
    (h₁.trans (mul_le_mul_of_nonneg_left hu hd.le))

end Planar.JS
