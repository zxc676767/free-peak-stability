import JSBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JS
open Dimension ND BP Ref CX
variable {n m : ℕ} {s u v a b l r x y z d c t k L : ℝ} {F G D : ℝ → ℝ} {f : Space n → ℝ}


theorem power_up (n : ℕ) (ha : 0≤a) (hb : 0≤b) (hx : a≤x) (hy : b≤x) :
    |a^(n+1)-b^(n+1)| ≤ ((n:ℝ)+1)*|a-b| * x^n := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))]
    exact (V.Cmp.pow_gap n hb h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hx _)
      (mul_nonneg (by positivity) (sub_nonneg.mpr h)))
  rw [abs_sub_comm,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha h _))]
  exact (V.Cmp.pow_gap n ha h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hy _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr h)))

theorem power_down (n : ℕ) (ha : 0≤a) (hb : 0≤b) :
    |a-b| * a^n ≤ |a^(n+1)-b^(n+1)| := by
  rw [pow_succ,pow_succ]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h n) hb]
  rw [abs_sub_comm,abs_sub_comm (a^n*a) _,abs_of_nonneg (sub_nonneg.mpr h)]
  refine le_trans ?_ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h n) hb]

theorem compare_G (h : Arc s G) (hl : 0<l) (hlb : l<b) (hz : l<z) :
    G b ≤ (T s b/T s l)*G z := by
  have he : G b ≤ (T s b/T s l)*G l := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (T_pos s hl)]
    linarith only [h.ratio l b hl hlb]
  exact he.trans (mul_le_mul_of_nonneg_left
    (h.mono (mem_Ioi.mpr hl) (mem_Ioi.mpr (hl.trans hz)) hz.le)
    (div_nonneg (T_pos s (hl.trans hlb)).le (T_pos s hl).le))

theorem Cross.power (h : Cross s u v F G) (hn : 0<n)
    (hl : 0<l) (hlb : l<b) (hv : v≤b) (hx : 0<x) (hxb : x≤b) (hz : l<z)
    (hk : 0<k) (hd : |F x-G x| ≤ k*|F z-G z|) :
    |G x^n-F x^n| ≤ ((n:ℝ)*k*(T s b/T s l)^(n-1))*|G z^n-F z^n| := by
  have hx' : x ∈ Ioi (0:ℝ) := hx
  have hb' : b ∈ Ioi (0:ℝ) := hl.trans hlb
  have hg := h.second.mono hx' hb' hxb
  have hf : F x ≤ G b := by
    rcases le_or_gt x v with he|he
    · exact (h.first.mono hx' (mem_Ioi.mpr (h.left.trans h.right)) he).trans
        (h.hi.le.trans (h.second.mono (mem_Ioi.mpr (h.left.trans h.right)) hb' hv))
    exact (h.above he).trans hg
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ,Nat.succ_sub_one]
    have ht := div_pos (T_pos s (hl.trans hlb)) (T_pos s hl)
    have hz' := hl.trans hz
    have hw := power_up n (h.second.pos _ hx).le (h.first.pos _ hx).le hg hf
    rw [abs_sub_comm (G x)] at hw
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤n+1))
      (pow_le_pow_left₀ (h.second.pos _ hb').le (compare_G h.second hl hlb hz) n)
      (pow_nonneg (h.second.pos _ hb').le n) (by positivity)
    have h2 := power_down n (h.second.pos _ hz').le (h.first.pos _ hz').le
    rw [abs_sub_comm (G z)] at h2
    refine (hw.trans h1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
    rw [mul_pow _ (G z)]
    exact le_of_eq (by ring)

end Planar.JS
