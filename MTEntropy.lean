import MTFamily

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

variable {u v : Space n → ℝ}

theorem ends_range {A : Set (ℝ → ℝ)} {F : (ℝ → ℝ) → ℝ}
    (he : Ends I A F S R) : F '' A = uIcc (F S) (F R) := by
  rcases he with h|h
  · have e : F S ∈ Icc (F S) (F R) := h.range_eq ▸ (mem_image_of_mem F h.left)
    exact h.range_eq.trans (uIcc_of_le e.2).symm
  have e : F R ∈ Icc (F R) (F S) := h.range_eq ▸ (mem_image_of_mem F h.left)
  exact h.range_eq.trans (uIcc_of_ge e.2).symm

theorem entropy_eq_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (hu : u ∈ family s f q k)
    (hsp : ∃ j b, Spline (interval s) (radius s u) j b ∧ j ≤ k+1)
    (hg : g ∈ family s f q k) :
    entropy g (q k) = entropy u (q k) ↔ EqOn (radius s g) (radius s u) (interval s) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have hg' := (family_iff hf hg.1 hn hs hg.2.1 hq).mp hg
  have hu' := (family_iff hf hu.1 hn hs hu.2.1 hq).mp hu
  rw [law_entropy hg.1 hn hs ho,law_entropy hu.1 hn hs ho,hg.2.1,hu.2.1]
  obtain ⟨j,b,hsp,hj⟩ := hsp
  exact ((convert_inj (max_lt_iff.mp ho).1 _).eq_iff
    (value_pos hn hs hq hg'.1 (law_value hg.1 hn q) le_rfl)
    (value_pos hn hs hq hu'.1 (law_value hu.1 hn q) le_rfl)).trans
      (spline_unique (system hn hs hq) hu' hsp hj hg')

theorem entropy_sign (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (hu : u ∈ family s f q k)
    (hsp : Spline (interval s) (radius s u) (k+1) false)
    (hg : g ∈ family s f q k) (hne : ¬ EqOn (radius s g) (radius s u) (interval s)) :
    0 < (entropy g (q k) - entropy u (q k)) * ∏ i ∈ Finset.range k, (q i - q k) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have hg' := (family_iff hf hg.1 hn hs hg.2.1 hq).mp hg
  have hu' := (family_iff hf hu.1 hn hs hu.2.1 hq).mp hu
  rw [law_entropy hg.1 hn hs ho,law_entropy hu.1 hn hs ho,hg.2.1,hu.2.1]
  exact convert_sign (max_lt_iff.mp ho).1 _
    (value_pos hn hs hq hg'.1 (law_value hg.1 hn q) le_rfl)
    (value_pos hn hs hq hu'.1 (law_value hu.1 hn q) le_rfl)
    (order_sign hq.distinct (system hn hs hq) hg'.1 hu'.1 hsp hne
      (fun i hi => (hg'.2 i hi).trans (hu'.2 i hi).symm))

theorem entropy_range (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (hu : u ∈ family s f q k) (hv : v ∈ family s f q k)
    (hsp : Spline (interval s) (radius s u) (k+1) false)
    (htp : Spline (interval s) (radius s v) (k+1) true)
    (hne : ¬ EqOn (radius s u) (radius s v) (interval s)) :
    (fun g => entropy g (q k)) '' family s f q k = uIcc (entropy u (q k)) (entropy v (q k)) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  have hu' := (family_iff hf hu.1 hn hs hu.2.1 hq).mp hu
  have hv' := (family_iff hf hv.1 hn hs hv.2.1 hq).mp hv
  have he := completion (system hn hs hq) (Nat.succ_pos k) (m:=fun i => value n s q i (radius s f))
    (law_value hf hn q) (fun _ _ => rfl) hu' hv' ⟨_,_,hsp,le_rfl⟩ ⟨_,_,htp,le_rfl⟩ hne
  rw [entropy_image hf hn hs hq,law_entropy hu.1 hn hs ho,law_entropy hv.1 hn hs ho,hu.2.1,hv.2.1]
  exact (congrArg (Set.image (convertH (q k) (M f))) (ends_range he)).trans
    (convert_range (max_lt_iff.mp ho).1 _
      (value_pos hn hs hq hu'.1 (law_value hu.1 hn q) le_rfl)
      (value_pos hn hs hq hv'.1 (law_value hv.1 hn q) le_rfl))

end Planar.MT
