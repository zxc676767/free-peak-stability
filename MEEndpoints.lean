import MEExact

/-! Endpoint existence, uniqueness of the endpoint radii, and the
closed interval for every further order. The same pair works for all
admissible continuations of the list of exponential tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}


open BP Ref Dimension ND
variable {f : Space n → ℝ}

theorem mixed_endpoints (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (h₁ : ∀ i < k+1, q i ≠ 1) (r : ℕ) :
    ∃ u ∈ mixedFamily s f q r k, ∃ v ∈ mixedFamily s f q r k,
      ((v = u ∧ (∃ j b, Spline (interval s) (radius s u) j b ∧ j < r+(k+1)) ∧
        ∀ g ∈ mixedFamily s f q r k, EqOn (radius s g) (radius s u) (interval s)) ∨
       (Spline (interval s) (radius s u) (r+(k+1)) false ∧
        Spline (interval s) (radius s v) (r+(k+1)) true ∧
        ¬ EqOn (radius s u) (radius s v) (interval s))) ∧
      ∀ p, Orders n s p (k+1) → (∀ i < k+1, p i ≠ 1) → (∀ i < k, p i = q i) →
        ExactMixed s f p r k u v := by
  have hc : radius s f ∈ mixedProfiles s f q r k := ⟨law_adm hf hn,fun _ _ => rfl⟩
  have h := mixed_system hn hs hq h₁ r
  have he := (constrained h (by omega) (m:=fun i => mixedValue n s r q i (radius s f))
    ((congrFun (mixed_zero n s r q) _).trans (law_value hf hn q)) ⟨_,hc⟩).2
  rcases he with ⟨S,_,⟨j,b,hsp,hj⟩,ha,_⟩|⟨S,T,hb,hl,⟨b,hsp,htp⟩,_⟩
  · have hh : f ∈ mixedFamily s f q r k := ⟨⟨hf,rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    have hspl := hsp.congr (ha _ hc)
    have hu : ∀ g ∈ mixedFamily s f q r k, EqOn (radius s g) (radius s f) (interval s) := by
      intro g hg
      exact (ha _ ((mixed_iff hf hg.1.1 hn hs hg.1.2.1 hq r).mp hg)).trans (ha _ hc).symm
    refine ⟨f,hh,f,hh,Or.inl ⟨rfl,⟨_,_,hspl,hj⟩,hu⟩,?_⟩
    intro p hp hp' e
    rw [mixed_family_congr e] at hh hu
    have hx := fun g hg => mixed_eq_iff hf hn hs hp hp' hh ⟨_,_,hspl,hj.le⟩ (g:=g) hg
    refine ⟨?_,fun g hg => ⟨hx g hg,hx g hg⟩⟩
    rw [uIcc_self]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨f,hh,rfl⟩)
    rintro _ ⟨g,hg,rfl⟩
    exact (hx _ hg).mpr (hu g hg)
  obtain ⟨u,hu,eu⟩ := realize_mixed hf hn hs hq h₁ hb.left
  obtain ⟨v,hv,ev⟩ := realize_mixed hf hn hs hq h₁ hb.right
  have hn' : ¬ EqOn (radius s u) (radius s v) (interval s) :=
    fun e => hl.ne (mom_congr h (eu.symm.trans (e.trans ev)) _)
  cases b
  · have hu' := hsp.congr eu
    have hv' := htp.congr ev
    exact ⟨u,hu,v,hv,Or.inr ⟨hu',hv',hn'⟩,mixed_pair hf hn hs hu hv hu' hv' hn'⟩
  have hu' := htp.congr ev
  have hv' := hsp.congr eu
  have hn'' : ¬ EqOn (radius s v) (radius s u) (interval s) := fun e => hn' e.symm
  exact ⟨v,hv,u,hu,Or.inr ⟨hu',hv',hn''⟩,mixed_pair hf hn hs hv hu hu' hv' hn''⟩

end Planar.MT
