import MEExp

/-! Exponential powers in the entropy coordinate. A Shannon column
differentiates to the zero-frequency exponential, with coefficient one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

def orderFactor (r : ℝ) := if r = 1 then 1 else 1-r

def wave (r y : ℝ) := if r = 1 then y else Real.exp ((1-r)*y)

theorem orderFactor_ne (r : ℝ) : orderFactor r ≠ 0 := by
  by_cases h : r = 1
  · simp [orderFactor,h]
  rw [orderFactor,if_neg h]
  exact sub_ne_zero.mpr (Ne.symm h)

theorem wave_deriv (r y : ℝ) : HasDerivAt (wave r)
    (orderFactor r * Real.exp ((1-r)*y)) y := by
  unfold wave
  by_cases h : r = 1
  · subst r; simpa [orderFactor] using hasDerivAt_id' y
  simp only [orderFactor,if_neg h]
  convert ((hasDerivAt_id' y).const_mul (1-r)).exp using 1
  ring

def waveSum (q : ℕ → ℝ) (c : Fin (j+1) → ℝ) (y : ℝ) :=
  c 0 + ∑ i : Fin j, c i.succ * wave (q i.val) y

theorem waveSum_deriv (q : ℕ → ℝ) (c : Fin (j+1) → ℝ) (y : ℝ) :
    HasDerivAt (waveSum q c)
      (expSum Finset.univ (fun i : Fin j => 1-q i.val)
        (fun i => c i.succ * orderFactor (q i.val)) y) y := by
  apply HasDerivAt.const_add
  apply HasDerivAt.sum
  intro i _
  rw [mul_assoc]
  exact (wave_deriv _ _).const_mul _

theorem combo_time (q : ℕ → ℝ) (s : ℝ) (c : Fin (j+1) → ℝ) (t : ℝ) :
    combo (orderTest s q) c t = waveSum q c (BP.time s t) := by
  rw [combo,Fin.sum_univ_succ]
  simp [orderTest,waveSum,wave]

theorem waveSum_zeros (hq : Set.InjOn q (Set.Iio k)) (hj : j ≤ k)
    (c : Fin (j+1) → ℝ) (hc : c ≠ 0) : Zeros univ (waveSum q c) j := by
  by_cases he : ∃ i : Fin j, c i.succ ≠ 0
  · obtain ⟨i,hi⟩ := he
    have hq' : Set.InjOn (fun i : Fin j => 1-q i.val) ↑(Finset.univ : Finset (Fin j)) := by
      intro u _ v _ huv
      exact Fin.ext (hq (u.isLt.trans_le hj) (v.isLt.trans_le hj) (sub_right_inj.mp huv))
    have hb := expSum_bound Finset.univ (c:=fun i : Fin j => c i.succ * orderFactor (q i.val))
      hq' ⟨i,Finset.mem_univ _,mul_ne_zero hi (orderFactor_ne _)⟩
    rw [Finset.card_univ,Fintype.card_fin] at hb
    have hl : 0 < j := Nat.zero_lt_of_lt i.isLt
    simpa only [Nat.sub_add_cancel hl] using rolle_bound (waveSum_deriv q c) hb
  push_neg at he
  have hn : c 0 ≠ 0 := by
    intro hz
    apply hc
    funext i
    exact Fin.cases hz (fun i => he i) i
  intro A hA
  have h₀ : A = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
    intro x hx
    have he' := (hA _ hx).2
    simp [waveSum,he,hn] at he')
  simp [h₀]

theorem order_cheb (s : ℝ) {q : ℕ → ℝ} {k : ℕ} (hq : Set.InjOn q (Set.Iio k)) :
    ∀ j ≤ k, ∀ c : Fin (j+1) → ℝ, c ≠ 0 → Zeros (BP.interval s) (combo (orderTest s q) c) j := by
  intro j hj c hc
  have hi : Set.InjOn (BP.time s) (BP.interval s) := by
    intro x hx y hy he
    rw [← BP.T_time hx,← BP.T_time hy,he]
  apply (waveSum_zeros hq hj c hc).substitute hi
  intro t _ ht
  rw [← combo_time]
  exact ht

end Planar.MT
