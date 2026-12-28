import MTTransport

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {n k i : ℕ} {R S w g : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {x y z : ℝ}


open BP Ref Dimension ND
variable {s : ℝ} {q : ℕ → ℝ} {f g : Space n → ℝ}

def family (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (k : ℕ) :=
  {g : Space n → ℝ | Law s g ∧ M g = M f ∧ ∀ i < k, entropy g (q i) = entropy f (q i)}

abbrev profiles (s : ℝ) (f : Space n → ℝ) (q : ℕ → ℝ) (k : ℕ) :=
  fiber (interval s) n (weight s) (orderTest s q) (k+1)
    (fun i => value n s q i (radius s f))

theorem family_iff (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hp : M g = M f) (hq : Orders n s q (k+1)) :
    g ∈ family s f q k ↔ radius s g ∈ profiles s f q k := by
  have he : ∀ i < k, entropy g (q i) = entropy f (q i) ↔
      value n s q (i+1) (radius s g) = value n s q (i+1) (radius s f) := by
    intro i hi
    have ho := hq.good i (by omega)
    rw [law_entropy hg hn hs ho,law_entropy hf hn hs ho,hp]
    exact (convert_inj (max_lt_iff.mp ho).1 _).eq_iff
      (value_pos hn hs hq (law_adm hg hn) (law_value hg hn q) (by omega))
      (value_pos hn hs hq (law_adm hf hn) (law_value hf hn q) (by omega))
  constructor
  · intro h
    refine ⟨law_adm hg hn,?_⟩
    rintro (_|i) hi
    · exact (law_value hg hn q).trans (law_value hf hn q).symm
    exact (he i (by omega)).mp (h.2.2 i (by omega))
  exact fun h => ⟨hg,hp,fun i hi => (he i hi).mpr (h.2 (i+1) (by omega))⟩

theorem realize_family (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) (hr : R ∈ profiles s f q k) :
    ∃ g ∈ family s f q k, EqOn (radius s g) R (interval s) := by
  have h := system hn hs hq
  have hm : value n s q 0 R = 1 := (hr.2 0 (by omega)).trans (law_value hf hn q)
  obtain ⟨g,_,_,hg,hp,_,_,he,_⟩ := realize_pR hn hf.M_eq.1
    (hr.1.pos h hm) hr.1.mono hr.1.conc ((value_mass n s q R).symm.trans hm)
  refine ⟨g,(family_iff hf hg hn hs hp hq).mpr ⟨law_adm hg hn,?_⟩,he⟩
  intro i hi
  exact (mom_congr h he i).trans (hr.2 i hi)

theorem entropy_image (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hq : Orders n s q (k+1)) :
    (fun g => entropy g (q k)) '' family s f q k =
      convertH (q k) (M f) '' (value n s q (k+1) '' profiles s f q k) := by
  have ho := hq.good k (Nat.lt_succ_self _)
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨_,⟨_,(family_iff hf hg.1 hn hs hg.2.1 hq).mp hg,rfl⟩,?_⟩
    simp only [law_entropy hg.1 hn hs ho,hg.2.1]
  rintro ⟨_,⟨R,hr,rfl⟩,rfl⟩
  obtain ⟨g,hg,he⟩ := realize_family hf hn hs hq hr
  refine ⟨g,hg,?_⟩
  simp only [law_entropy hg.1 hn hs ho,hg.2.1]
  exact congrArg _ (mom_congr (system hn hs hq) he _)

theorem Spline.congr {b : Bool} (h : Spline I R i b) (he : EqOn S R I) :
    Spline I S i b := by
  obtain ⟨a,c,A,u,ha,hc,hA,hR,h'⟩ := h
  exact ⟨a,c,A,u,ha,hc,hA,fun t ht => (he ht).trans (hR _ ht),h'⟩

end Planar.MT
