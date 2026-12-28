import MEGrid
import MSSign

/-! Exact orientation for any ordering of Rényi constraints, with
Shannon allowed either as an earlier or as the final order. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

theorem increment_pair (r : ℝ) : 0 < increment r * orderFactor r := by
  rcases lt_trichotomy r 1 with h|rfl|h
  · have hp := Real.one_lt_exp_iff.mpr (sub_pos.mpr h)
    rw [increment,orderFactor,if_neg h.ne,if_neg h.ne,baseExp]
    exact mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hp)) (sub_pos.mpr h)
  · simp [increment,orderFactor]
  have hp := Real.exp_lt_one_iff.mpr (sub_neg.mpr h)
  rw [increment,orderFactor,if_neg h.ne',if_neg h.ne',baseExp]
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hp)) (sub_neg.mpr h)

theorem base_pair (h : x ≠ y) : 0 < (baseExp y-baseExp x)*(x-y) := by
  rcases lt_or_gt_of_ne h with he|he
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_exp.mpr (sub_lt_sub_left he _))) (sub_neg.mpr he)
  exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (sub_lt_sub_left he _))) (sub_pos.mpr he)

theorem ratio_pair (hq : Set.InjOn q (Set.Iio (k+1))) :
    0 < (increment (q k) * ∏ i ∈ Finset.range k, (baseExp (q k)-baseExp (q i))) *
      (orderFactor (q k) * ∏ i ∈ Finset.range k, (q i-q k)) := by
  rw [mul_mul_mul_comm,← Finset.prod_mul_distrib]
  apply mul_pos (increment_pair _)
  apply Finset.prod_pos
  intro i hi
  have hl := Finset.mem_range.mp hi
  exact base_pair (fun he => hl.ne (hq (Nat.lt_succ_of_lt hl) (Nat.lt_succ_self _) he))

theorem order_orientation (hq : Set.InjOn q (Set.Iio (k+1)))
    (h : System (BP.interval s) n w (orderTest s q) (k+1)) :
    let L := orderFactor (q k) * ∏ i ∈ Finset.range k, (q i-q k)
    L ≠ 0 ∧ (0 < L ↔
      (orient (BP.interval s) (orderTest s q) (k+1+1) ↔
        orient (BP.interval s) (orderTest s q) (k+1))) := by
  have hp := ratio_pair hq
  have ha := left_ne_zero_of_mul hp.ne'
  have hb := right_ne_zero_of_mul hp.ne'
  have he := (pos_pair ha hb).mp hp
  have hm : k+1 ≤ k+1+1 := by omega
  have hv := V_ne h hm (mesh_mem s _) (mesh_strict s _).injective
  refine ⟨hb,?_⟩
  rw [← V_ordered h hm (mesh_strict s _) (mesh_mem s _),
    ← V_ordered h le_rfl (mesh_strict s _) (mesh_mem s _),mesh_next,pos_pair hv ha,he]
  tauto

theorem order_sign {s : ℝ} {q : ℕ → ℝ} {k n : ℕ} {w : ℝ → ℝ}
    (hq : Set.InjOn q (Set.Iio (k+1)))
    (h : System (BP.interval s) n w (orderTest s q) (k+1))
    {R S : ℝ → ℝ} (hr : Adm (BP.interval s) R) (hs : Adm (BP.interval s) S)
    (hsp : Spline (BP.interval s) S (k+1) false)
    (hne : ¬ EqOn R S (BP.interval s))
    (he : ∀ i < k+1, mom (BP.interval s) n w (orderTest s q i) R =
      mom (BP.interval s) n w (orderTest s q i) S) :
    let d := mom (BP.interval s) n w (orderTest s q (k+1)) R -
      mom (BP.interval s) n w (orderTest s q (k+1)) S
    0 < d * (if q k = 1 then 1 else 1-q k) * ∏ i ∈ Finset.range k, (q i-q k) := by
  obtain ⟨b,x,hc⟩ := many_changes h hr hs hne he le_rfl
  have hb := (hsp.count h.dom hr hc).2 rfl
  have hm : MaxChain (BP.interval s) (R-S) (k+1) b x := by
    refine ⟨hc,?_⟩
    intro d y hy
    exact Nat.not_succ_le_self _ (hsp.count h.dom hr hy).1
  obtain ⟨_,hn,hp⟩ := max_change h le_rfl hr hs he hm
  obtain ⟨hl,hl'⟩ := order_orientation hq h
  simp only [hb,Bool.not_false,eq_self_iff_true,true_iff] at hp
  dsimp only
  rw [mul_assoc]
  exact (pos_pair (sub_ne_zero.mpr hn) hl).mpr (sub_pos.trans (hp.trans hl'.symm))

end Planar.MT
