import BADScale
import BADHeight
import BAHChart
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAD
open Dimension ND NP NJ OP OT OQ BL HG
variable {n : ℕ} {A B C K Y : Set (Space n)} {a r b c t l d : ℝ}
  {S H J U : ℕ → Set (Space n)} {δ : ℕ → ℝ} {F : Dir n → ℝ}
  {ω : Dir n} {p : Dual n}
open Ref JS LU
variable {s u v y : ℝ} {f g : Space n → ℝ} {e : Space n ≃L[ℝ] Space n}
  {o w z x : Space n} {D N : ℝ}

theorem fit_bound (hn : 0<n) (hy : 0<y) (hc : 0≤offsetF s u v f)
    (hc' : offsetF s u v f≤1)
    (hm : BAQ.Matches s u v f g e o w z K a x) (ht : y≠ -BAQ.shift s u v f K)
    (h : PR.Solid K) (hr : 0<r) (hK : closedBall 0 r ⊆ K)
    (hD : 0<D) (hd : 0<d) (hu : d≤1) (hd' : d=Real.sqrt (V.errorV s f))
    (he : |T (-s) (BAQ.shift s u v f K)-offsetF s u v f|≤D*d)
    (hx : |a| *‖x‖ ≤ D*r) (hv : volume.real K ≤ 2) :
    IsCompact (BAQ.chart s u v f g e o w z y) ∧
    (T s y+offsetF s u v f)^n*HG.delta K (BAQ.chart s u v f g e o w z y) ≤
      4*cost n D*d*(1+T s y)^n := by
  have hp := T_pos s hy
  have hl := add_pos_of_pos_of_nonneg hp hc
  have hq : 1≤1+T s y := le_add_of_nonneg_right hp.le
  have hw : T s y+offsetF s u v f ≤ 1+T s y := by linarith only [hc']
  rcases lt_or_gt_of_ne ht with ht|ht
  · have hh : BAQ.chart s u v f g e o w z y = ∅ := by
      simp [BAQ.chart,hm.2.2.2.2 y ht,NJ.center]
    rw [hh,delta_empty]
    have ht' := T_strict s ht
    rw [JGTV.reflect] at ht'
    have hb : |0-(T s y+offsetF s u v f)|≤D*d := by
      rw [zero_sub,abs_neg,abs_of_pos hl]
      linarith only [ht',(abs_le.mp he).1]
    have hi := power_le n hD hd hu hl hq hw le_rfl hb
    rw [zero_pow hn.ne',sub_zero] at hi
    have hh' := (pow_le_pow_left₀ hl.le (le_add_of_nonneg_right
      (by positivity : 0≤2*(D*d))) n).trans hi
    have ho := mul_le_mul hh' hv h.pos.le ((pow_pos hl n).le.trans hh')
    exact ⟨isCompact_empty,by linarith only [ho,hh',(pow_pos hl n)]⟩

  rw [hm.2.2.2.1 y hy ht,BAQ.fit,←hd']
  have ht' := T_strict s ht
  rw [JGTV.reflect] at ht'
  refine ⟨shell_compact h _ _,motion h hr hK hD hd hu hl hq hw (by linarith only [ht']) ?_ ?_ hv⟩
  · rwa [add_sub_add_left_eq_sub]
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hl,abs_mul,abs_of_pos hd,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hl]
  linarith only [mul_le_mul_of_nonneg_left hx hd.le]

end Planar.BAD
