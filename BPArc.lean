import BPBase

/-! The two boundary families satisfy all transformed-time arc inequalities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem T_arc (s : ℝ) : Arc s (T s) := by
  refine ⟨fun _ hx => T_pos s hx, (T_strict s).monotone.monotoneOn _,
    fun x y _ _ => (mul_comm _ _).le, ?_⟩
  exact fun _ _ _ _ _ _ _ _ _ _ _ he => he.le

theorem constant_arc (s : ℝ) (hc : 0 < c) : Arc s (fun _ => c) := by
  refine ⟨fun _ _ => hc, fun _ _ _ _ _ => le_rfl,
    fun x y _ hxy => mul_le_mul_of_nonneg_right (T_strict s hxy).le hc.le, ?_⟩
  intro x y z a b _ _ _ _ _ hab _
  rw [← add_mul,hab,one_mul]

theorem add_arc (h : Arc s F) (hc : 0 ≤ c) : Arc s (fun y => F y+c) := by
  refine ⟨fun y hy => add_pos_of_pos_of_nonneg (h.pos y hy) hc,
    fun _ hx _ hy hxy => add_le_add (h.mono hx hy hxy) le_rfl, ?_, ?_⟩
  · intro x y hx hxy
    rw [mul_add,mul_add]
    exact add_le_add (h.ratio x y hx hxy) (mul_le_mul_of_nonneg_right (T_strict s hxy).le hc)
  · intro x y z i j hx hy hz hi hj hij he
    rw [mul_add,mul_add,add_add_add_comm,← add_mul,hij,one_mul]
    exact add_le_add (h.chord x y z i j hx hy hz hi hj hij he) le_rfl

theorem low_arc (s : ℝ) (ha : 0 < a) : Arc s (low s a) := by
  refine ⟨fun y hy => lt_min (T_pos s hy) ha,fun x _ y _ hxy =>
    min_le_min ((T_strict s).monotone hxy) le_rfl,?_,?_⟩
  · intro x y hx hxy
    simp only [low]
    rcases le_total (T s x) a with h|h
    · rw [min_eq_left h,mul_comm (T s y)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (T_pos s hx).le
    · rw [min_eq_right h,min_eq_right (h.trans (T_strict s hxy).le)]
      exact mul_le_mul_of_nonneg_right (T_strict s hxy).le ha.le
  · intro x y z i j _ _ _ hi hj hij he
    unfold low
    apply le_min
    · rw [← he]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hi)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hj)
    · calc
        _ ≤ i*a+j*a := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hi)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hj)
        _ = _ := by rw [← add_mul,hij,one_mul]

theorem high_arc (s : ℝ) (hc : 0 ≤ c) : Arc s (high s c) := add_arc (T_arc s) hc

theorem cap_above (s : ℝ) (y : ℝ) : s*T s y < 1 := by
  by_cases h : s = 0
  · simp [h]
  rw [T,if_neg h,mul_div_cancel₀ _ h]
  exact sub_lt_self _ (Real.exp_pos _)

theorem reach (ha : 0 < a) (hs : s*a < 1) : ∃ y > 0, T s y = a := by
  suffices ∃ y, T s y = a by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,(T_strict s).lt_iff_lt.mp (by rw [T_zero,hy]; exact ha),hy⟩
  by_cases h : s = 0
  · exact ⟨a,by simp [T,h]⟩
  refine ⟨Real.log (1-s*a)/(-s),?_⟩
  rw [T,if_neg h,mul_div_cancel₀ _ (neg_ne_zero.mpr h),
    Real.exp_log (sub_pos.mpr hs),sub_sub_cancel,mul_div_cancel_left₀ _ h]

theorem ceases (ha : 0 < a) (h : 1 ≤ s*a) : low s a = T s := by
  have hs : 0 < s := pos_of_mul_pos_left (zero_lt_one.trans_le h) ha.le
  ext y
  exact min_eq_left (le_of_mul_le_mul_left ((cap_above s y).le.trans h) hs)

end Planar.BP

