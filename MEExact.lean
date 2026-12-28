import MEMixed

/-! Every mixed list of ordinary moments and Rényi entropies has common
endpoint profiles for all further distinct non-Shannon orders. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}


open BP Ref Dimension ND
variable {f g u v : Space n → ℝ} {r i : ℕ}

def ExactMixed (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (r k : ℕ) (u v : Space n → ℝ) :=
  (fun g => entropy g (q k)) '' mixedFamily s f q r k =
    uIcc (entropy u (q k)) (entropy v (q k)) ∧
  ∀ g ∈ mixedFamily s f q r k,
    (entropy g (q k) = entropy u (q k) ↔ EqOn (radius s g) (radius s u) (interval s)) ∧
    (entropy g (q k) = entropy v (q k) ↔ EqOn (radius s g) (radius s v) (interval s))

theorem mixed_eq_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (h₁ : ∀ i < k+1, q i ≠ 1) (hu : u ∈ mixedFamily s f q r k)
    (hsp : ∃ j b, Spline (interval s) (radius s u) j b ∧ j ≤ r+(k+1))
    (hg : g ∈ mixedFamily s f q r k) :
    entropy g (q k) = entropy u (q k) ↔ EqOn (radius s g) (radius s u) (interval s) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have hg' := (mixed_iff hf hg.1.1 hn hs hg.1.2.1 hq r).mp hg
  have hu' := (mixed_iff hf hu.1.1 hn hs hu.1.2.1 hq r).mp hu
  rw [law_entropy hg.1.1 hn hs ho,law_entropy hu.1.1 hn hs ho,hg.1.2.1,hu.1.2.1]
  obtain ⟨j,b,hsp,hj⟩ := hsp
  refine ((convert_inj (max_lt_iff.mp ho).1 _).eq_iff
    (value_pos hn hs hq hg'.1 (law_value hg.1.1 hn q) le_rfl)
    (value_pos hn hs hq hu'.1 (law_value hu.1.1 hn q) le_rfl)).trans ?_
  rw [← mixed_exp n s r q k]
  exact spline_unique (mixed_system hn hs hq h₁ r) hu' hsp hj hg'

theorem mixed_of_pair (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (h₁ : ∀ i < k+1, q i ≠ 1)
    (hu : u ∈ mixedFamily s f q r k) (hv : v ∈ mixedFamily s f q r k)
    (hsp : Spline (interval s) (radius s u) (r+(k+1)) false)
    (htp : Spline (interval s) (radius s v) (r+(k+1)) true)
    (hne : ¬ EqOn (radius s u) (radius s v) (interval s)) :
    ExactMixed s f q r k u v := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have hu' := (mixed_iff hf hu.1.1 hn hs hu.1.2.1 hq r).mp hu
  have hv' := (mixed_iff hf hv.1.1 hn hs hv.1.2.1 hq r).mp hv
  have he := completion (mixed_system hn hs hq h₁ r) (by omega)
    (m:=fun i => mixedValue n s r q i (radius s f))
    ((congrFun (mixed_zero n s r q) _).trans (law_value hf hn q))
    (fun _ _ => rfl) hu' hv' ⟨_,_,hsp,le_rfl⟩ ⟨_,_,htp,le_rfl⟩ hne
  refine ⟨?_,fun _ hg => ⟨mixed_eq_iff hf hn hs hq h₁ hu ⟨_,_,hsp,le_rfl⟩ hg,
    mixed_eq_iff hf hn hs hq h₁ hv ⟨_,_,htp,le_rfl⟩ hg⟩⟩
  rw [mixed_image hf hn hs hq h₁,law_entropy hu.1.1 hn hs ho,law_entropy hv.1.1 hn hs ho,
    hu.1.2.1,hv.1.2.1]
  refine (congrArg (Set.image (convertH (q k) (M f))) (ends_range he)).trans ?_
  change convertH (q k) (M f) '' uIcc (mixedValue n s r q (r+(k+1)) (radius s u))
    (mixedValue n s r q (r+(k+1)) (radius s v)) = _
  rw [mixed_exp]
  exact convert_range (max_lt_iff.mp ho).1 _
    (value_pos hn hs hq hu'.1 (law_value hu.1.1 hn q) le_rfl)
    (value_pos hn hs hq hv'.1 (law_value hv.1.1 hn q) le_rfl)

theorem mixed_family_congr {p : ℕ → ℝ} (he : ∀ i < k, p i = q i) :
    mixedFamily s f q r k = mixedFamily s f p r k := by
  ext g
  simp only [mixedFamily,mem_setOf_eq,family]
  refine and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => ?_
  rw [he i hi]

theorem mixed_pair (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : u ∈ mixedFamily s f q r k) (hv : v ∈ mixedFamily s f q r k)
    (hsp : Spline (interval s) (radius s u) (r+(k+1)) false)
    (htp : Spline (interval s) (radius s v) (r+(k+1)) true)
    (hne : ¬ EqOn (radius s u) (radius s v) (interval s)) :
    ∀ p, Orders n s p (k+1) → (∀ i < k+1, p i ≠ 1) → (∀ i < k, p i = q i) →
      ExactMixed s f p r k u v := by
  intro p hp hp' he
  rw [mixed_family_congr he] at hu hv
  exact mixed_of_pair hf hn hs hp hp' hu hv hsp htp hne

end Planar.MT
