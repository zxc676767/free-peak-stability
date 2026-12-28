import NLFlow

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

def heights (s m : ℝ) (K : ℝ → Set (Space n)) (p : Space n) :=
  insert (0:ℝ) {r | ∃ y≥0, p∈K (T s y) ∧ r=m*Real.exp (-y)}

def roof (s m : ℝ) (K : ℝ → Set (Space n)) (p : Space n) := sSup (heights s m K p)

theorem heights_upper (hm : 0<m) (s : ℝ) (K : ℝ → Set (Space n)) (p : Space n) :
    m∈upperBounds (heights s m K p) := by
  rintro r (rfl|⟨t,ht,_,rfl⟩)
  · exact hm.le
  exact mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem roof_max (hm : 0<m) (s : ℝ) (K : ℝ → Set (Space n)) (p : Space n) :
    0≤roof s m K p ∧ roof s m K p≤m :=
  ⟨le_csSup ⟨_,heights_upper hm s K p⟩ (mem_insert _ _),
    csSup_le ⟨_,mem_insert _ _⟩ (heights_upper hm s K p)⟩

theorem roof_iff (h : Flow K) (hm : 0<m) (hy : 0≤y) :
    m*Real.exp (-y) ≤ roof s m K p ↔ p∈K (T s y) := by
  refine ⟨?_,fun hp => le_csSup ⟨_,heights_upper hm s K p⟩ (Or.inr ⟨y,hy,hp,rfl⟩)⟩
  intro hp
  apply (h.closed p).mem_of_tendsto
    (((T_continuous s).tendsto y).mono_left (nhdsWithin_le_nhds (s:=Ioi y)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh : m*Real.exp (-t) < roof s m K p :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg ht)) hm).trans_le hp
  obtain ⟨r,hr,hlt⟩ := exists_lt_of_lt_csSup (show (heights s m K p).Nonempty from
    ⟨_,mem_insert _ _⟩) hh
  rcases hr with rfl|⟨v,hv,hv',rfl⟩
  · exact False.elim (not_lt.mpr (mul_pos hm (Real.exp_pos _)).le hlt)
  have hvt := neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hm.le))
  exact h.mono ((T_strict s hvt).le) hv'

theorem roof_M (h : Flow K) (hm : 0<m) (s : ℝ) : M (roof s m K) = m := by
  obtain ⟨p,hp⟩ := h.start
  have hp' := (roof_iff (s:=s) h hm le_rfl).mpr (show p∈K (T s 0) by rwa [T_zero])
  rw [neg_zero,Real.exp_zero,mul_one] at hp'
  refine IsGreatest.csSup_eq ⟨⟨p,le_antisymm (roof_max hm s K p).2 hp'⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (roof_max hm s K p).2

theorem roof_usc (h : Flow K) (hm : 0<m) (s : ℝ) : UpperSemicontinuous (roof s m K) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c ≤ 0
  · have he : roof s m K ⁻¹' Ici c = univ :=
      eq_univ_of_forall fun p => hc.trans (roof_max hm s K p).1
    rw [he]
    exact isClosed_univ
  by_cases hcm : c ≤ m
  · let y := Real.log (m/c)
    have hc' : 0 < c := not_le.mp hc
    have hy : 0 ≤ y := Real.log_nonneg ((one_le_div hc').mpr hcm)
    have he : m * Real.exp (-y) = c := by
      rw [Real.exp_neg,Real.exp_log (div_pos hm hc'),inv_div,mul_div_cancel₀ _ hm.ne']
    have e : roof s m K ⁻¹' Ici c = K (T s y) := by
      ext x
      rw [mem_preimage,mem_Ici,← he,roof_iff h hm hy]
    rw [e]
    exact (h.compact _).isClosed
  · have he : roof s m K ⁻¹' Ici c = ∅ :=
      eq_empty_of_forall_not_mem fun x hx => hcm (le_trans hx (roof_max hm s K x).2)
    rw [he]
    exact isClosed_empty

end Planar.NL
