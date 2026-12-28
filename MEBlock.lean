import MECheb

/-! Initial ordinary moments and distinct non-Shannon Rényi orders.
The polynomial block precedes the exponential block. Differentiation
reduces its degree while preserving every exponential column. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.MT
variable {I : Set ℝ} {R S D w : ℝ → ℝ} {s x y : ℝ} {q : ℕ → ℝ}
  {m n j k : ℕ}

variable {r i : ℕ}

def block (r : ℕ) (q : ℕ → ℝ) (i : ℕ) (y : ℝ) :=
  if i ≤ r then y^i else wave (q (i-r-1)) y

def factor (r : ℕ) (q : ℕ → ℝ) (i : ℕ) :=
  if i ≤ r then (i:ℝ)+1 else 1-q (i-r-1)

def blockSum (r : ℕ) (q : ℕ → ℝ) (c : Fin (j+1) → ℝ) (y : ℝ) :=
  ∑ i, c i * block r q i.val y

theorem block_deriv (hn : ∀ i < k, q i ≠ 1) (hi : i < r+k+1) (x : ℝ) :
    factor r q i ≠ 0 ∧
    HasDerivAt (block (r+1) q (i+1)) (factor r q i * block r q i x) x := by
  unfold factor block
  by_cases h : i ≤ r
  · simp only [if_pos h,if_pos (Nat.succ_le_succ h)]
    refine ⟨by positivity,?_⟩
    simpa using (hasDerivAt_id' x).pow (i+1)
  have hh := hn (i-r-1) (by omega)
  simp only [if_neg h,if_neg (show ¬i+1 ≤ r+1 by omega),Nat.add_sub_add_right]
  refine ⟨sub_ne_zero.mpr hh.symm,?_⟩
  have hv := wave_deriv (q (i-r-1)) x
  unfold wave at hv
  simpa only [orderFactor,wave,if_neg hh] using hv

theorem blockSum_deriv (hn : ∀ i < k, q i ≠ 1) (hj : j ≤ r+k)
    (c : Fin (j+2) → ℝ) (x : ℝ) :
    HasDerivAt (blockSum (r+1) q c)
      (blockSum r q (fun i : Fin (j+1) => c i.succ * factor r q i.val) x) x := by
  have he : blockSum (r+1) q c = fun y =>
      c 0 + ∑ i : Fin (j+1), c i.succ * block (r+1) q (i.val+1) y := by
    funext y
    rw [blockSum,Fin.sum_univ_succ]
    simp [block]
  rw [he]
  apply HasDerivAt.const_add
  apply HasDerivAt.sum
  intro i _
  rw [mul_assoc]
  exact (block_deriv hn (r:=r) (i:=i.val) (by omega) x).2.const_mul _

theorem block_const (r : ℕ) (q : ℕ → ℝ) {c : Fin (j+1) → ℝ}
    (hc : c ≠ 0) (he : ∀ i : Fin j, c i.succ = 0) :
    Zeros univ (blockSum r q c) j := by
  have hz : c 0 ≠ 0 := fun h => hc (funext (fun i => Fin.cases h he i))
  intro A hA
  have h₀ : A = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
    intro t ht
    have hh := (hA t ht).2
    rw [blockSum,Fin.sum_univ_succ] at hh
    simp [he,block,hz] at hh)
  simp [h₀]

theorem block_zeros (hq : Set.InjOn q (Set.Iio k)) (hn : ∀ i < k, q i ≠ 1) (r : ℕ)
    (hj : j ≤ r+k) (c : Fin (j+1) → ℝ) (hc : c ≠ 0) :
    Zeros univ (blockSum r q c) j := by
  induction r generalizing j with
  | zero =>
    have he : blockSum 0 q c = waveSum q c := by
      funext y
      rw [blockSum,Fin.sum_univ_succ,waveSum]
      simp [block]
    rw [he]
    exact waveSum_zeros hq (by omega) c hc
  | succ r ih =>
    cases j with
    | zero => exact block_const _ _ hc (fun i => Fin.elim0 i)
    | succ j =>
      by_cases he : ∀ i : Fin (j+1), c i.succ = 0
      · exact block_const _ _ hc he
      push_neg at he
      obtain ⟨i,hi⟩ := he
      have hj' : j ≤ r+k := by omega
      apply rolle_bound (blockSum_deriv hn hj' c)
      apply ih hj'
      intro hz
      exact mul_ne_zero hi (block_deriv hn (r:=r) (i:=i.val) (by omega) 0).1 (congrFun hz i)

def mixedTest (s : ℝ) (r : ℕ) (q : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  block r q i (BP.time s t)

theorem mixed_cheb (s : ℝ) (r : ℕ) (hq : Set.InjOn q (Set.Iio k))
    (hn : ∀ i < k, q i ≠ 1) : ∀ j ≤ r+k, ∀ c : Fin (j+1) → ℝ,
      c ≠ 0 → Zeros (BP.interval s) (combo (mixedTest s r q) c) j := by
  intro j hj c hc
  have hi : Set.InjOn (BP.time s) (BP.interval s) := by
    intro x hx y hy he
    rw [← BP.T_time hx,← BP.T_time hy,he]
  exact (block_zeros hq hn r hj c hc).substitute hi (fun t _ ht => ht)

end Planar.MT
