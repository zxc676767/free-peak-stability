import BADMotion
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}

variable {D M q : ℝ} {z : Space n}

def cost (n : ℕ) (D : ℝ) := 3*D*(n:ℝ)*(1+2*D)^(n-1)

theorem power_le (n : ℕ) (hD : 0<D) (hd : 0<d) (hu : d≤1)
    (hl : 0<l) (hq : 1≤q) (hw : l≤q) (hb : 0≤b) (he : |b-l|≤D*d) :
    (l+2*(D*d))^n-b^n ≤ cost n D*d*q^n := by
  have h := abs_le.mp he
  have ha : b≤l+2*(D*d) := by linarith [mul_pos hD hd]
  have hi := abs_pow_sub_pow_le (l+2*(D*d)) b n
  rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg hb,abs_of_nonneg (hb.trans ha),
    max_eq_left ha] at hi
  refine ((le_abs_self _).trans hi).trans ?_
  have hg : l+2*(D*d)≤(1+2*D)*q := by
    linarith only [hw,mul_le_mul_of_nonneg_left (hu.trans hq) hD.le]
  have hp := pow_le_pow_left₀ (hb.trans ha) hg (n-1)
  rw [mul_pow] at hp
  have hq' := zero_lt_one.trans_le hq
  have hx := pow_le_pow_right₀ hq (Nat.sub_le n 1)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (show l+2*(D*d)-b≤3*D*d by linarith only [h.1]) (Nat.cast_nonneg (α:=ℝ) n))
    (hp.trans (mul_le_mul_of_nonneg_left hx (by positivity))) (by positivity) (by positivity))
  unfold cost
  exact le_of_eq (by ring)

theorem motion (h : PR.Solid K) (hr : 0<r) (hK : closedBall 0 r ⊆ K)
    (hD : 0<D) (hd : 0<d) (hu : d≤1)
    (hl : 0<l) (hq : 1≤q) (hw : l≤q) (hb : 0<b) (he : |b-l|≤D*d)
    (hz : ‖z‖ ≤ D*d/l*r) (hv : volume.real K ≤ 2) :
    l^n*delta K (shell K z (b/l)) ≤ 4*cost n D*d*q^n := by
  have hx : b/l≤1+D*d/l := by
    rw [one_add_div hl.ne',div_le_div_iff_of_pos_right hl]
    linarith only [(abs_le.mp he).2]
  have hi := mul_le_mul_of_nonneg_left
    (shell_bound h hr hK (div_pos (mul_pos hD hd) hl) (div_pos hb hl) hz hx) (pow_pos hl n).le
  rw [←mul_assoc,mul_add,mul_sub,mul_sub,mul_one,←mul_pow,←mul_pow,mul_div_cancel₀ _ hl.ne',
    show l*(1+2*(D*d/l))=l+2*(D*d) by field_simp] at hi
  have ht := power_le n hD hd hu hl hq hw hb.le he
  have hi' := power_le n hD hd hu hl hq hw hl.le (by rw [sub_self,abs_zero];positivity)
  have hp : 0≤cost n D*d*q^n := by unfold cost; have := zero_lt_one.trans_le hq; positivity
  exact hi.trans ((mul_le_mul (add_le_add hi' ht) hv h.pos.le (add_nonneg hp hp)).trans
    (le_of_eq (by ring)))

end Planar.BAD
