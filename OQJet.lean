import ONSharp

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open Polynomial

/-- Limits on any infinite set of test parameters determine the whole
polynomial limit and both derivatives. -/
theorem jet_exists {P : ℕ → Polynomial ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    (hs : S.Infinite) (hd : ∀ j, (P j).natDegree≤n)
    (hp : ∀ t∈S, Tendsto (fun j => (P j).eval t) atTop (𝓝 (g t))) :
    ∃ Q : Polynomial ℝ, Q.natDegree≤n ∧ Jet P Q := by
  induction n generalizing S P g with
  | zero =>
    obtain ⟨a,ha⟩ := hs.nonempty
    have he (j : ℕ) : P j=Polynomial.C ((P j).eval a) := by
      rw [eq_C_of_natDegree_le_zero (hd _),eval_C]
    refine ⟨Polynomial.C (g a),by simp,?_⟩
    intro x t ht
    rw [show P=fun j => Polynomial.C ((P j).eval a) from funext he]
    simp only [eval_C,derivative_C,map_zero,eval_zero]
    exact ⟨hp a ha,tendsto_const_nhds,tendsto_const_nhds⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hs.nonempty
    have h₀ (j : ℕ) : (P j /ₘ (X-Polynomial.C a)).natDegree≤n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      have := hd j
      omega
    let k (t : ℝ) := (g t-g a)/(t-a)
    have h₁ (t : ℝ) (ht : t∈S \ {a}) :
        Tendsto (fun j => (P j /ₘ (X-Polynomial.C a)).eval t) atTop (𝓝 (k t)) := by
      have hne : t-a≠0 := sub_ne_zero.mpr (show t≠a from ht.2)
      refine (((hp t ht.1).sub (hp a ha)).div_const (t-a)).congr' (Eventually.of_forall fun j => ?_)
      have he := congrArg (fun q : Polynomial ℝ => q.eval t) (restore (P j) a)
      simp only [ON.step,eval_add,eval_mul,eval_C,eval_sub,eval_X] at he
      exact (div_eq_iff hne).mpr (by linarith only [he])
    obtain ⟨Q,hQ,hj⟩ := ih (hs.diff (finite_singleton a)) h₀ h₁
    refine ⟨ON.step a (g a) Q,step_degree hQ ..,?_⟩
    simpa only [restore] using hj.step_limit a (hp a ha)

theorem jet {P : ℕ → Polynomial ℝ} {Q : Polynomial ℝ} {S : Set ℝ}
    (hs : S.Infinite) (hd : ∀ j, (P j).natDegree≤n)
    (hp : ∀ t∈S, Tendsto (fun j => (P j).eval t) atTop (𝓝 (Q.eval t))) :
    Jet P Q := by
  obtain ⟨R,_,hr⟩ := jet_exists hs hd hp
  have he : R=Q := R.eq_of_infinite_eval_eq Q <| hs.mono fun t ht =>
    tendsto_nhds_unique (hr (fun _ => t) t tendsto_const_nhds).1 (hp t ht)
  rwa [←he]

end Planar.OQ
