import YKHull
import NAGap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}

theorem chord (hr : 0≤r) (ht : 0≤t) (hu : t≤1) (n : ℕ) :
    (1+r*t)^n ≤ 1+((1+r)^n-1)*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0≤1+r*t)).trans ?_
    have hp := one_le_pow₀ (n:=n) (show 1≤1+r by linarith)
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hr)
      (mul_nonneg ht (sub_nonneg.mpr hu))]

theorem drop (hn : 0<n) (ha : 0≤a) (hc : 0≤c) (ht : 0≤t) (hu : t≤1)
    (h : a≤c*(1-t)) : c^n*t ≤ |c^n-a^n| := by
  have hi := pow_le_pow_left₀ ha h n
  rw [mul_pow] at hi
  have hj := pow_le_pow_of_le_one (sub_nonneg.mpr hu)
    (show 1-t≤1 by linarith) (show 1≤n from hn)
  rw [pow_one] at hj
  apply le_trans _ (le_abs_self _)
  linarith only [hi,mul_le_mul_of_nonneg_left hj (pow_nonneg hc n)]

theorem gain (hn : 0<n) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hl : 0≤l) (hr : 0≤r) (hu : |t|≤1) (h₁ : a≤c*(1+t))
    (h₂ : b≤c*(1-t)) (h₃ : l≤c*(1+r*|t|)) :
    l^n-c^n ≤ (1+r)^n*(|c^n-a^n|+|c^n-b^n|) := by
  have h : c^n*|t| ≤ |c^n-a^n|+|c^n-b^n| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at hu ⊢
      exact (drop hn hb hc h hu h₂).trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [abs_of_nonpos h] at hu ⊢
    exact (drop hn ha hc (neg_nonneg.mpr h) hu (by simpa)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hi := pow_le_pow_left₀ hl h₃ n
  rw [mul_pow] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left (chord hr (abs_nonneg t) hu n) (pow_nonneg hc n),
    mul_le_mul_of_nonneg_left h (by positivity : 0≤(1+r)^n),
    mul_nonneg (pow_nonneg hc n) (abs_nonneg t)]

theorem radial_gain (hn : 0<n) (h : Pair A B C) (hy : PR.Solid Y)
    (hp : Touch C ω.1 p) (he : supVal Y p ≤ (1-a)*supVal A p+a*supVal B p) :
    power (YK.upper C Y) ω-power C ω ≤
      (1+|2*a-1|)^n*(|power C ω-power A ω|+|power C ω-power B ω|) := by
  have hu := YK.solid h.c hy
  have hz := interior_mono (YK.left C Y) h.c0
  obtain ⟨ht,h₁,h₂,_⟩ := ray_compare h hp
  refine gain hn (ray h.a h.a0 hp.nz).1.le (ray h.b h.b0 hp.nz).1.le
    (ray h.c h.c0 hp.nz).1.le (ray hu hz hp.nz).1.le (abs_nonneg _) ht h₁ h₂ ?_
  have hm := sup_midpoint h.a h.b h.c h.mid p
  rw [hp.support] at hm
  have hl := ray_le hu hz hp.nz p
  rw [hp.eq,YK.sup_upper h.c hy,hp.support] at hl
  rw [show reach C ω.1=(gauge C ω.1)⁻¹ from rfl,inv_mul_eq_div,
    le_div_iff₀ (gauge_good h.c h.c0 hp.nz)]
  refine hl.trans (max_le (le_add_of_nonneg_right (by positivity)) (he.trans ?_))
  rw [←abs_mul]
  have hk := neg_le_abs ((2*a-1)*(supVal A p-1))
  linarith only [hk,congrArg (fun x : ℝ => a*x) hm]

end Planar.BAD
