import MSFixed
import MSCount

/-! The sign theorem for complete Chebyshev systems. A prescribed
moment through k-1 forces at least k sign changes, without a spline
hypothesis. For a competing spline of index at most k the sign of
the final moment difference depends only on its type and the system. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I J : Set ℝ} {R S D w : ℝ → ℝ} {η : ℕ → ℝ → ℝ}
  {m n j k : ℕ} {x y z : ℝ} {b d : Bool}

theorem max_change (h : System I n w η k) (hm : m ≤ k) (hr : Adm I R) (hs : Adm I S)
    (he : ∀ i < k, mom I n w (η i) R = mom I n w (η i) S)
    (hc : MaxChain I (R-S) m d x) :
    m = k ∧ mom I n w (η k) R ≠ mom I n w (η k) S ∧
    (mom I n w (η k) S < mom I n w (η k) R ↔
      (d = true ↔ (orient I η (k+1) ↔ orient I η k))) := by
  obtain ⟨u,hu,hi,hx,hv⟩ := fixed_sign h hm hr hs hc
  obtain ⟨ht,ht'⟩ := test_int h hm hr hs u he
  obtain ⟨hz,hp⟩ := integral_sign h.dom.isOpen (test_cont h hm hr hs u) ht hc.1.mem hx hv
  rw [ht'] at hz hp
  have hd := right_ne_zero_of_mul hz
  have hne := sub_ne_zero.mp hd
  have he' := le_antisymm hm (le_of_not_gt fun hl => hne (he m hl))
  subst m
  refine ⟨rfl,hne,?_⟩
  have hK : k ≤ k+1 := by omega
  rw [pos_pair (V_ne h hK hi hu.injective) hd,sub_pos,V_ordered h hK hu hi] at hp
  tauto

theorem distinct_sign (hne : ¬EqOn R S I) : ∃ x ∈ I, (R-S) x ≠ 0 := by
  by_contra! hn
  exact hne (fun _ hx => sub_eq_zero.mp (hn _ hx))

theorem many_changes (h : System I n w η k) (hr : Adm I R) (hs : Adm I S)
    (hne : ¬EqOn R S I) (he : ∀ i < k, mom I n w (η i) R = mom I n w (η i) S)
    (hm : m ≤ k) : ∃ d x, Chain I (R-S) m d x := by
  induction m with
  | zero =>
    obtain ⟨x,hx,hh⟩ := distinct_sign hne
    rcases lit.cases hh true with hx'|hx'
    · exact ⟨true,x,hx,hx'⟩
    exact ⟨false,x,hx,hx'⟩
  | succ m ih =>
    obtain ⟨d,x,hx⟩ := ih (by omega)
    by_contra! hp
    exact (Nat.ne_of_lt hm) (max_change h (by omega) hr hs he
      (show MaxChain I (R-S) m d x from ⟨hx,fun {b y} => hp b y⟩)).1

def direction (I : Set ℝ) (η : ℕ → ℝ → ℝ) (k : ℕ) : Bool :=
  decide (¬(orient I η (k+1) ↔ orient I η k))

theorem sign (h : System I n w η k) :
    ∃ o : Bool, ∀ {R S : ℝ → ℝ} {j : ℕ} {b : Bool},
      Adm I R → Adm I S → Spline I S j b → j ≤ k → ¬ EqOn R S I →
      (∀ i < k, mom I n w (η i) R = mom I n w (η i) S) →
      j = k ∧ (if b = o then mom I n w (η k) S < mom I n w (η k) R
        else mom I n w (η k) R < mom I n w (η k) S) := by
  refine ⟨direction I η k,?_⟩
  intro R S j b hr hs hsp hj hne he
  obtain ⟨d,x,hc⟩ := many_changes h hr hs hne he le_rfl
  obtain ⟨hkj,hb⟩ := hsp.count h.dom hr hc
  have hm : MaxChain I (R-S) k d x := by
    refine ⟨hc,?_⟩
    intro d' y hy
    have hl := (hsp.count h.dom hr hy).1
    omega
  have hjk := le_antisymm hj hkj
  obtain ⟨_,hn,hp⟩ := max_change h le_rfl hr hs he hm
  rw [hb hjk.symm] at hp
  have hdir : b = direction I η k ↔
      ((!b) = true ↔ (orient I η (k+1) ↔ orient I η k)) := by
    cases b <;> simp [direction]
  refine ⟨hjk,?_⟩
  split
  · next h' => exact hp.mpr (hdir.mp h')
  next h' => exact lt_of_le_of_ne (not_lt.mp (fun e => h' (hdir.mpr (hp.mp e)))) hn

end Planar.MT
