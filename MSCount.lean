import MSChain
import MSKnots

/-! An induction on alternating chains counts disjoint knots. In
the equality case the terminal sign is determined by the slope. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

variable {a c : ℝ} {A : Finset ℝ}

def below (A : Finset ℝ) (x : ℝ) := A.filter (· < x)

theorem below_le (A : Finset ℝ) (x : ℝ) : (below A x).card ≤ A.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem below_growth (h : ∃ p ∈ A, x < p ∧ p < z) : (below A x).card < (below A z).card := by
  obtain ⟨p,hp,hxp,hpz⟩ := h
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpz⟩,fun hh => asymm hxp (Finset.mem_filter.mp hh).2⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨h₁,h₂.trans (hxp.trans hpz)⟩

theorem below_lt (h : ∃ p ∈ A, x < p) : (below A x).card < A.card := by
  obtain ⟨p,hp,hxp⟩ := h
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨p,hp,fun hh => asymm hxp (Finset.mem_filter.mp hh).2⟩)

theorem Form.positive_end (h : Form I S a c A) (hd : Dom I) (hr : Adm I R) (ha : 0 ≤ a)
    (hc : Chain I (R-S) m true x) :
    m ≤ 2*(below A x).card + (if 0 < a then 1 else 0) := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rcases m with _|(_|m)
    · exact Nat.zero_le _
    · by_cases hp : 0 < a
      · rw [if_pos hp]; omega
      have he := le_antisymm (not_lt.mp hp) ha
      subst a
      obtain ⟨y,hyx,hy⟩ := hc.2.2
      obtain ⟨p,hp',hpx⟩ := h.first hd hr hy.mem hc.mem hyx
        (sub_neg.mp hy.sign) (sub_pos.mp hc.sign)
      have hh : 0 < (below A x).card :=
        Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp',hpx⟩⟩
      omega
    obtain ⟨y,hyx,hy⟩ := hc.2.2
    obtain ⟨z,hzy,hz⟩ := hy.2.2
    have hh := below_growth (h.triple hr hz.mem hy.mem hc.mem hzy hyx
      (sub_pos.mp hz.sign) (sub_neg.mp hy.sign) (sub_pos.mp hc.sign))
    have hl := ih m (by omega) hz
    omega

theorem Spline.count (h : Spline I S j b) (hd : Dom I) (hr : Adm I R)
    (hc : Chain I (R-S) m d x) : m ≤ j ∧ (m = j → d = !b) := by
  obtain ⟨a,c,A,u,ha,hc',_,hs,hj,hb,hp⟩ := h
  have hf : Form I S a c A := ⟨u,hs⟩
  cases d with
  | true =>
    have hl := hf.positive_end hd hr ha hc
    have hu := below_le A x
    by_cases he : 0 < c
    · rw [if_pos he] at hj
      exact ⟨by omega,fun hm => by omega⟩
    rw [if_neg he] at hj
    have hb' : b = false := Bool.eq_false_iff.mpr (mt hb.mp he)
    exact ⟨by omega,fun _ => by simp [hb']⟩
  | false =>
    cases m with
    | zero => exact ⟨hp.le,fun h => (hp.ne h).elim⟩
    | succ m =>
      obtain ⟨y,hyx,hy⟩ := hc.2.2
      have hl := hf.positive_end hd hr ha hy
      by_cases he : 0 < c
      · rw [if_pos he] at hj
        have hu := below_le A y
        exact ⟨by omega,fun _ => by simp [hb.mpr he]⟩
      rw [if_neg he] at hj
      have h₀ := le_antisymm (not_lt.mp he) hc'
      subst c
      have hu := below_lt (hf.last hr hy.mem hc.mem hyx (sub_pos.mp hy.sign) (sub_neg.mp hc.sign))
      exact ⟨by omega,fun hm => by omega⟩

end Planar.MT
