import JSGeometry

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


/-- Every exact common-peak maximizer incurs at most linear distance if
the peak is freed. The hypothesis on A records the clipping upper coefficient. -/
theorem separation (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    {A : ℝ} (ha : ((1 / moment n (T s) 0) / ((n:ℝ)+1)) / V.coeff n s < A) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (P : ℝ → Prop) (m : ℝ), 0<m → P m →
      ∀ f : Space n → ℝ, Law s f → V.errorV s f ≤ ε →
      TD.dist s f = V.modulus n s ε P →
        V.errorV s f = ε ∧ FP.dist s f < A*ε := by
  obtain ⟨b,_,h⟩ := exact_geometry hn hs
  obtain ⟨q,hq,ht⟩ := near_iff.mp (flat_free hn hs ha)
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hq)]
    with ε he hp hq'
  obtain ⟨d,hd,_,_,hP⟩ := he
  intro P m hm hpm f hf hε heq
  obtain ⟨hv,hmodel⟩ := ((hP P m hm hpm).2.2 f hf hε).mp heq
  have hf' := (PR.upper_geometric_iff hf hn hd.1.le).mpr hmodel
  have hh := ht f hf (by rw [hv];exact ⟨hp,hq'⟩)
  rw [matched_eq hn hs hd.1 (BL.moments hf hn hs hf').1,hv] at hh
  exact ⟨hv,hh hf'⟩

end Planar.JS
