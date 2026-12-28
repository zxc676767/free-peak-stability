import HRIdentity
import BLExtremal

/-! A single pair of densities works for all admissible orders.
Either equality at one nontrivial order determines the corresponding
normalized level profile and hence equality throughout the range. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.HR
open Dimension ND CX BL
variable {n : ℕ} {s q m a c k : ℝ} {f g l u : Space n → ℝ} {P : Prop}

structure OrderAt (f g : Space n → ℝ) (q : ℝ) (P : Prop) : Prop where
  Y_le : momentY f q ≤ momentY g q
  Y_eq : momentY f q = momentY g q ↔ P
  Z_le : momentZ f q ≤ momentZ g q
  Z_eq : momentZ f q = momentZ g q ↔ P
  gap_le : q < 1 → gap f q ≤ gap g q
  gap_ge : 1 < q → gap g q ≤ gap f q
  gap_eq : gap f q = gap g q ↔ P

theorem compare (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ho : Comparison f g P) (hq : max 0 (-(n:ℝ)*s) < q) (hne : q ≠ 1) :
    OrderAt f g q P := by
  have hp := (max_lt_iff.mp hq).1
  have he := sub_ne_zero.mpr hne.symm
  have hx := strict_exp he
  have h₁ := intY hf hn hs hq
  have h₂ := intY hg hn hs hq
  have hl : momentY f q ≤ momentY g q := ho.original.weak _ hx.convexOn h₁ h₂
  have hq' : momentY f q = momentY g q ↔ P := ho.original.equal _ hx h₁ h₂
  have hl' := Real.log_le_log (Y_pos hf hn hs hq) hl
  have e := gap_Y hf hn hs hq hne
  have e' := gap_Y hg hn hs hq hne
  refine ⟨hl,hq',?_,?_,fun h => ?_,fun h => ?_,?_⟩
  · rw [Z_eq_Y hf hp,Z_eq_Y hg hp]
    exact div_le_div_of_nonneg_right hl hp.le
  · rw [Z_eq_Y hf hp,Z_eq_Y hg hp,div_left_inj' hp.ne']
    exact hq'
  · rw [e,e']
    exact div_le_div_of_nonneg_right hl' (sub_nonneg.mpr h.le)
  · rw [e,e']
    exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr h.le) hl'
  rw [e,e',div_left_inj' he,← hq']
  exact ⟨Real.log_injOn_pos (Y_pos hf hn hs hq) (Y_pos hg hn hs hq),congrArg Real.log⟩

theorem simultaneous (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hk : 0 < k)
    (hm : m ∈ Ioo 0 (Center.mu n s)) :
    ∃ (a c : ℝ) (l u : Space n → ℝ),
      (0 < a ∧ s*a < 1 ∧ BP.avg n (BP.low s a) = m) ∧
      (0 < c ∧ BP.avg n (BP.high s c) = m) ∧
      (Law s l ∧ M l = k ∧ ProfileOf l (BP.low s a) ∧ mean l = m) ∧
      (Law s u ∧ M u = k ∧ ProfileOf u (BP.high s c) ∧ mean u = m) ∧
      ∀ f : Space n → ℝ, Law s f → mean f = m →
      ∀ q : ℝ, max 0 (-(n:ℝ)*s) < q → q ≠ 1 →
        OrderAt l f q (ProfileOf f (BP.low s a)) ∧
        OrderAt f u q (ProfileOf f (BP.high s c)) := by
  obtain ⟨a,⟨⟨ha,hb⟩,hx⟩,_⟩ := BP.low_match hn hs hm
  obtain ⟨c,⟨hc,hy⟩,_⟩ := BP.high_match hn hs hm
  obtain ⟨l,u,⟨hl,hlk,hlp,hlm,_⟩,⟨hu,huk,hup,hum,_⟩,ho,_⟩ :=
    BL.extremal hn hs hk ha hc hx hy
  refine ⟨a,c,l,u,⟨ha,hb,hx⟩,⟨hc,hy⟩,⟨hl,hlk,hlp,hlm⟩,⟨hu,huk,hup,hum⟩,?_⟩
  intro f hf he q hq hne
  exact ⟨compare hl hf hn hs (ho f hf he).1 hq hne,
    compare hf hu hn hs (ho f hf he).2 hq hne⟩

end Planar.HR
