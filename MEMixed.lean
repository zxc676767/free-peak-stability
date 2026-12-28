import MEOrdinary
import MTEntropy

/-! Exact conversion of mixed constraints at the density level. We keep
the zeroth moment in the formulas to include normalization. When r is
positive, the first ordinary moment already fixes Shannon entropy. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}


open BP Ref Dimension ND
variable {f g : Space n → ℝ} {r i : ℕ}

def mixedFamily (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (r k : ℕ) :=
  {g ∈ family s f q k | ∀ i ≤ r, ordinary g i = ordinary f i}

abbrev mixedValue (n : ℕ) (s : ℝ) (r : ℕ) (q : ℕ → ℝ) (i : ℕ) :=
  mom (interval s) n (weight s) (mixedTest s r q i)

abbrev mixedProfiles (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (r k : ℕ) :=
  fiber (interval s) n (weight s) (mixedTest s r q) (r+(k+1))
    (fun i => mixedValue n s r q i (radius s f))

theorem mixed_zero (n : ℕ) (s : ℝ) (r : ℕ) (q : ℕ → ℝ) :
    mixedValue n s r q 0 = value n s q 0 := by
  have e : mixedTest s r q 0 = orderTest s q 0 := by
    ext t; simp [mixedTest,block,orderTest]
  rw [mixedValue,e]

theorem mixed_poly (n : ℕ) (s : ℝ) (q : ℕ → ℝ) (hi : i ≤ r) :
    mixedValue n s r q i = mom (interval s) n (weight s) (fun t => (time s t)^i) := by
  have e : mixedTest s r q i = fun t => (time s t)^i := by
    ext t; simp only [mixedTest,block,if_pos hi]
  rw [mixedValue,e]

theorem mixed_exp (n : ℕ) (s : ℝ) (r : ℕ) (q : ℕ → ℝ) (i : ℕ) :
    mixedValue n s r q (r+(i+1)) = value n s q (i+1) := by
  have e : mixedTest s r q (r+(i+1)) = orderTest s q (i+1) := by
    ext t; simp [mixedTest,block,wave,orderTest]
  rw [mixedValue,e]

theorem mixed_iff (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hp : M g = M f) (hq : Orders n s q (k+1)) (r : ℕ) :
    g ∈ mixedFamily s f q r k ↔ radius s g ∈ mixedProfiles s f q r k := by
  change (g ∈ family s f q k ∧ _) ↔ _
  rw [family_iff hf hg hn hs hp hq,ordinary_iff hg hf hn hs]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h.1,?_⟩
    intro i hi
    change mixedValue n s r q i _ = mixedValue n s r q i _
    by_cases he : i ≤ r
    · rw [mixed_poly n s q he]; exact h' i he
    obtain ⟨j,rfl⟩ : ∃ j, i = r+(j+1) := ⟨i-r-1,by omega⟩
    rw [mixed_exp]
    exact h.2 (j+1) (by omega)
  intro h
  refine ⟨⟨h.1,?_⟩,?_⟩
  · rintro (_|j) hj
    · exact (law_value hg hn q).trans (law_value hf hn q).symm
    have hh : mixedValue n s r q (r+(j+1)) _ = mixedValue n s r q (r+(j+1)) (radius s f) := h.2 (r+(j+1)) (by omega)
    rw [mixed_exp] at hh
    exact hh
  intro i hi
  have hh : mixedValue n s r q i _ = mixedValue n s r q i (radius s f) := h.2 i (by omega)
  rw [mixed_poly n s q hi] at hh
  exact hh

theorem realize_mixed (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (h₁ : ∀ i < k+1, q i ≠ 1)
    (hr : R ∈ mixedProfiles s f q r k) :
    ∃ g ∈ mixedFamily s f q r k, EqOn (radius s g) R (interval s) := by
  have h := mixed_system hn hs hq h₁ r
  have hm : mixedValue n s r q 0 R = 1 :=
    (hr.2 0 (by omega)).trans ((congrFun (mixed_zero n s r q) _).trans (law_value hf hn q))
  have hm' := hr.1.pos h hm
  rw [mixed_zero] at hm
  obtain ⟨g,_,_,hg,hp,_,_,he,_⟩ := realize_pR hn hf.M_eq.1
    hm' hr.1.mono hr.1.conc ((value_mass n s q R).symm.trans hm)
  refine ⟨g,(mixed_iff hf hg hn hs hp hq r).mpr ⟨law_adm hg hn,?_⟩,he⟩
  intro i hi
  exact (mom_congr h he i).trans (hr.2 i hi)

theorem mixed_image (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (h₁ : ∀ i < k+1, q i ≠ 1) (r : ℕ) :
    (fun g => entropy g (q k)) '' mixedFamily s f q r k =
      convertH (q k) (M f) '' (mixedValue n s r q (r+(k+1)) '' mixedProfiles s f q r k) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  rw [mixed_exp]
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨_,⟨_,(mixed_iff hf hg.1.1 hn hs hg.1.2.1 hq r).mp hg,rfl⟩,?_⟩
    simp only [law_entropy hg.1.1 hn hs ho,hg.1.2.1]
  rintro ⟨_,⟨R,hr,rfl⟩,rfl⟩
  obtain ⟨g,hg,he⟩ := realize_mixed hf hn hs hq h₁ hr
  refine ⟨g,hg,?_⟩
  simp only [law_entropy hg.1.1 hn hs ho,hg.1.2.1]
  exact congrArg _ (mom_congr (system hn hs hq) he _)

end Planar.MT
