import MTEntropy

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

variable {u v : Space n → ℝ}

def ExactOrders (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (k : ℕ)
    (u v : Space n → ℝ) :=
  (fun g => entropy g (q k)) '' family s f q k = uIcc (entropy u (q k)) (entropy v (q k)) ∧
  ∀ g ∈ family s f q k,
    (entropy g (q k) = entropy u (q k) ↔ EqOn (radius s g) (radius s u) (interval s)) ∧
    (entropy g (q k) = entropy v (q k) ↔ EqOn (radius s g) (radius s v) (interval s)) ∧
    (¬ EqOn (radius s g) (radius s u) (interval s) →
      0 < (entropy g (q k) - entropy u (q k)) * ∏ i ∈ Finset.range k, (q i - q k))

theorem renyi_pair (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : u ∈ family s f q k) (hv : v ∈ family s f q k)
    (hsp : Spline (interval s) (radius s u) (k+1) false)
    (htp : Spline (interval s) (radius s v) (k+1) true)
    (hne : ¬ EqOn (radius s u) (radius s v) (interval s)) :
    ∀ p, Orders n s p (k+1) → (∀ i < k, p i = q i) → ExactOrders s f p k u v := by
  intro p hp he
  have hh : family s f q k = family s f p k := by
    ext g
    simp only [family,mem_setOf_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => ?_
    rw [he i hi]
  rw [hh] at hu hv
  exact ⟨entropy_range hf hn hs hp hu hv hsp htp hne,fun _ hg =>
    ⟨entropy_eq_iff hf hn hs hp hu ⟨_,_,hsp,le_rfl⟩ hg,
      entropy_eq_iff hf hn hs hp hv ⟨_,_,htp,le_rfl⟩ hg,entropy_sign hf hn hs hp hu hsp hg⟩⟩

/-- Any feasible list can be specified by one witness density. The last slot
of q is an arbitrary admissible completion. The pair works for all completions. -/
theorem renyi (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hq : Orders n s q (k+1)) :
    ∃ u ∈ family s f q k, ∃ v ∈ family s f q k,
      ((v = u ∧ (∃ j b, Spline (interval s) (radius s u) j b ∧ j < k+1) ∧
        ∀ g ∈ family s f q k, EqOn (radius s g) (radius s u) (interval s)) ∨
       (Spline (interval s) (radius s u) (k+1) false ∧
        Spline (interval s) (radius s v) (k+1) true ∧
        ¬ EqOn (radius s u) (radius s v) (interval s))) ∧
      ∀ p, Orders n s p (k+1) → (∀ i < k, p i = q i) → ExactOrders s f p k u v := by
  have hc : radius s f ∈ profiles s f q k := ⟨law_adm hf hn,fun _ _ => rfl⟩
  have h := system hn hs hq
  have he := (constrained h (Nat.succ_pos k) (m:=fun i => value n s q i (radius s f))
    (law_value hf hn q) ⟨_,hc⟩).2
  rcases he with ⟨S,hs',⟨j,b,hsp,hj⟩,ha,_⟩|⟨S,T,hb,hl,⟨b,hsp,htp⟩,_⟩
  · have hh : f ∈ family s f q k := ⟨hf,rfl,fun _ _ => rfl⟩
    have hspl := hsp.congr (ha _ hc)
    have hu : ∀ g ∈ family s f q k, EqOn (radius s g) (radius s f) (interval s) := by
      intro g hg
      exact (ha _ ((family_iff hf hg.1 hn hs hg.2.1 hq).mp hg)).trans (ha _ hc).symm
    refine ⟨f,hh,f,hh,Or.inl ⟨rfl,⟨_,_,hspl,hj⟩,hu⟩,?_⟩
    intro p hp e
    have hd : f ∈ family s f p k := ⟨hf,rfl,fun _ _ => rfl⟩
    have he' : ∀ g ∈ family s f p k, EqOn (radius s g) (radius s f) (interval s) := by
      intro g hg
      apply hu g ⟨hg.1,hg.2.1,?_⟩
      intro i hi
      rw [← e _ hi]
      exact hg.2.2 _ hi
    have hx := fun g hg => entropy_eq_iff hf hn hs hp hd ⟨_,_,hspl,hj.le⟩ (g:=g) hg
    refine ⟨?_,fun g hg => ⟨hx g hg,hx g hg,fun hne => (hne (he' _ hg)).elim⟩⟩
    rw [uIcc_self]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨f,hd,rfl⟩)
    rintro _ ⟨g,hg,rfl⟩
    exact (hx _ hg).mpr (he' g hg)
  obtain ⟨u,hu,eu⟩ := realize_family hf hn hs hq hb.left
  obtain ⟨v,hv,ev⟩ := realize_family hf hn hs hq hb.right
  have hn' : ¬ EqOn (radius s u) (radius s v) (interval s) :=
    fun e => hl.ne (mom_congr h (eu.symm.trans (e.trans ev)) _)
  cases b
  · have hu' := hsp.congr eu
    have hv' := htp.congr ev
    exact ⟨u,hu,v,hv,Or.inr ⟨hu',hv',hn'⟩,renyi_pair hf hn hs hu hv hu' hv' hn'⟩
  have hu' := hsp.congr eu
  have hv' := htp.congr ev
  have hn'' : ¬ EqOn (radius s v) (radius s u) (interval s) := fun e => hn' e.symm
  exact ⟨v,hv,u,hu,Or.inr ⟨hv',hu',hn''⟩,renyi_pair hf hn hs hv hu hv' hu' hn''⟩

end Planar.MT
