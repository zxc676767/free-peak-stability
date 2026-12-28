import BPMoment

/-! Compact normalization of the truncated and shifted profiles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

abbrev J := Icc (0:ℝ) 1

def flat (s b y : ℝ) := T s y / max b ((1-b)*T s y)
def blend (s b u y : ℝ) := (1-u)*flat s b y + u

theorem flat_zero (s : ℝ) (hy : 0 < y) : flat s 0 y = 1 := by
  rw [flat,sub_zero,one_mul,max_eq_right (T_pos s hy).le,div_self (T_pos s hy).ne']

theorem flat_one (s : ℝ) : flat s 1 = T s := by
  ext y
  simp [flat]

theorem den_pos (s : ℝ) (hb : b ∈ J) (hy : 0 < y) : 0 < max b ((1-b)*T s y) := by
  rcases hb.1.eq_or_lt with h|h
  · rw [← h,sub_zero,one_mul]
    exact (T_pos s hy).trans_le (le_max_right _ _)
  exact h.trans_le (le_max_left _ _)

theorem flat_low (s : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) (hy : 0 < y) :
    flat s b y = (1/b) * low s (b/(1-b)) y := by
  have hb' := sub_pos.mpr hb.2
  have hb0 := hb.1
  unfold flat low
  rcases le_total ((1-b)*T s y) b with h|h
  · rw [max_eq_left h,min_eq_left ((le_div_iff₀ hb').mpr (by rw [mul_comm];exact h))]
    ring
  · rw [max_eq_right h,min_eq_right ((div_le_iff₀ hb').mpr (by rw [mul_comm];exact h))]
    have hp := T_pos s hy
    field_simp
    ring

theorem flat_high (s : ℝ) (hb : b ∈ J) (hy : 0 < y) :
    flat s b y ≤ high s 1 y := by
  have ht := T_pos s hy
  rw [high,flat,div_le_iff₀ (den_pos s hb hy)]
  linarith only [le_max_right b ((1-b)*T s y),
    mul_le_mul_of_nonneg_right (le_max_left b ((1-b)*T s y)) ht.le]

theorem arc_congr (h : Arc s F) (he : ∀ y > 0, G y = F y) : Arc s G := by
  constructor
  · intro x hx
    rw [he x hx]
    exact h.pos x hx
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact h.mono hx hy hxy
  · intro x y hx hxy
    rw [he x hx,he y (hx.trans hxy)]
    exact h.ratio x y hx hxy
  · intro x y z i j hx hy hz hi hj hij he'
    rw [he x hx,he y hy,he z hz]
    exact h.chord x y z i j hx hy hz hi hj hij he'

theorem flat_arc (s : ℝ) (hb : b ∈ J) : Arc s (flat s b) := by
  rcases hb.1.eq_or_lt with h|h
  · rw [← h]
    exact arc_congr (constant_arc s one_pos) fun _ => flat_zero _
  rcases hb.2.eq_or_lt with e|e
  · rw [e,flat_one]
    exact T_arc s
  exact arc_congr ((low_arc s (div_pos h (sub_pos.mpr e))).mul (one_div_pos.mpr h))
    fun _ hy => flat_low s ⟨h,e⟩ hy

theorem blend_arc (s : ℝ) (hb : b ∈ J) (hu : u ∈ J) : Arc s (blend s b u) := by
  rcases hu.2.eq_or_lt with e|e
  · rw [e]
    unfold blend
    simp only [sub_self,zero_mul,zero_add]
    exact constant_arc s one_pos
  exact add_arc ((flat_arc s hb).mul (sub_pos.mpr e)) hu.1

theorem blend_high (s : ℝ) (hb : b ∈ J) (hu : u ∈ J) (hy : 0 < y) :
    blend s b u y ≤ high s 1 y := by
  have hf := mul_le_mul_of_nonneg_left (flat_high s hb hy) (sub_nonneg.mpr hu.2)
  unfold blend
  unfold high at *
  linarith only [hf,mul_nonneg hu.1 (T_pos s hy).le]

theorem blend_zero (s b : ℝ) : blend s b 0 = flat s b := by ext; simp [blend]

theorem blend_one (s b : ℝ) : blend s b 1 = fun _ => 1 := by ext; simp [blend]

theorem blend_high_eq (s : ℝ) (hu : u < 1) :
    blend s 1 u = fun y => (1-u) * high s (u/(1-u)) y := by
  ext y
  rw [blend,flat_one,high,mul_add,mul_div_cancel₀ _ (sub_pos.mpr hu).ne']

end Planar.BP

