import JSUpper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

def rad (A : Set (Space n)) := volume.real A ^ (1/(n:ℝ))

theorem rad_pow (A : Set (Space n)) (hn : 0<n) : rad A ^ n = volume.real A :=
  CX.rroot measureReal_nonneg hn

theorem rad_pos (ha : PR.Solid A) : 0<rad A :=
  Real.rpow_pos_of_pos ha.pos _

theorem rad_one (ha : volume.real A=1) : rad A=1 := by rw [rad,ha,Real.one_rpow]

theorem clipped (n : ℕ) (hx : 1≤x) :
    min (x^n-1) 1 ≤ 2^n*(x-1) := by
  rcases le_total x 2 with h|h
  · apply (min_le_left _ _).trans
    induction n with
    | zero => simp only [pow_zero,sub_self,one_mul];exact sub_nonneg.mpr hx
    | succ n ih =>
      have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hx) h n)
        (sub_nonneg.mpr hx)
      rw [pow_succ,pow_succ]
      linarith only [he,ih]
  exact (min_le_right _ _).trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by linarith))

theorem small_cap (hd : 0≤d) (hd' : d≤2)
    (hr : 0≤r) (h : d ≤ C * Real.sqrt r) :
    d^2 ≤ max (C^2) 4 * min r 1 := by
  rcases le_total r 1 with hv|hv
  · rw [min_eq_left hv]
    have he := pow_le_pow_left₀ hd h 2
    rw [mul_pow,Real.sq_sqrt hr] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  rw [min_eq_right hv,mul_one]
  apply le_trans _ (le_max_right _ _)
  nlinarith only [hd,hd']

theorem bound_two (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : volume.real A=1) (hw : volume.real B=1) (w : Space n) :
    delta (shell A w 1) B ≤ 2 := by
  have hu := measureReal_mono (μ:=volume) (show shell A w 1 \ B ⊆ shell A w 1
    from diff_subset) (shell_compact ha w 1).measure_lt_top.ne
  have ht := measureReal_mono (μ:=volume) (show B \ shell A w 1 ⊆ B
    from diff_subset) hb.compact.measure_lt_top.ne
  rw [shell_vol _ _ zero_le_one,one_pow,one_mul,hv] at hu
  rw [delta]
  linarith only [hu,ht,hw]

theorem mix_compact (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) :
    IsCompact (JS.mix A B t) := (ha.compact.smul t).add (hb.compact.smul (1-t))

theorem mix_convex (ha : PR.Solid A) (hb : PR.Solid B) (t : ℝ) :
    Convex ℝ (JS.mix A B t) := (ha.convex.smul t).add (hb.convex.smul (1-t))

theorem mix_comm (A B : Set (Space n)) (t : ℝ) :
    JS.mix A B t = JS.mix B A (1-t) := by rw [JS.mix,JS.mix,sub_sub_cancel,add_comm]

theorem mid_one (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : volume.real A=1) (hw : volume.real B=1) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    1 ≤ rad (JS.mix A B t) := by
  have hu := JS.mix_lb hn ha hb hv hw ht
  exact Real.one_le_rpow hu (by positivity)

end Planar.LW
