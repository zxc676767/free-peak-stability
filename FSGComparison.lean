import FSGDeriv

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FSG
open BP
variable {s l m a b c u v t y : ℝ}

variable {h : ℝ}

theorem G_neg (hs : 0 < 1+s) (hn : s < 0) (hl : 0 ≤ l)
    (hh : 0 < h) (he : h^2=1+s) : G s l = H h (h*l) := by
  have hz := mul_nonneg hh.le hl
  have hz' : h*(h*l) = (1+s)*l := by rw [← mul_assoc,← sq,he]
  have hi : 1-s*((1-Real.exp (-((1+s)*l)))/(1+s)) =
      A h (h*l)*Real.exp (-((1+s)*l)) := by
    rw [A,hz',he,Real.exp_neg]
    have hq := Real.exp_pos ((1+s)*l)
    field_simp
    ring
  rw [G,if_pos hn.le,time,if_neg hn.ne,hi,
    Real.log_mul (A_pos hh hz).ne' (Real.exp_pos _).ne',Real.log_exp,H,hz',he]
  rw [show 1-(1+s) = -s by ring]
  field_simp [hn.ne]
  ring

theorem G_pos (hp : 0 < s) (hl : 0 ≤ l)
    (hh : 0 < h) (he : h^2=1+s) : G s l = H h⁻¹ (h*l) := by
  have hz := mul_nonneg hh.le hl
  have hz' : h⁻¹*(h*l) = l := inv_mul_cancel_left₀ hh.ne' l
  have hi : (1+s)-s*Real.exp (-l) =
      A h⁻¹ (h*l)*Real.exp (-l) := by
    rw [A,hz',inv_pow,he,div_inv_eq_mul,Real.exp_neg]
    have hq := Real.exp_pos l
    field_simp
    ring
  rw [G,if_neg (not_le.mpr hp),hi,Real.log_mul (A_pos (inv_pos.mpr hh) hz).ne'
    (Real.exp_pos _).ne',Real.log_exp,H,hz',inv_pow,he]
  rw [show 1-(1+s)⁻¹=s/(1+s) by field_simp]
  field_simp
  ring

theorem G_le (hs : 0 < 1+s) (hl : 0 ≤ l) :
    G s l ≤ Real.sqrt (1+s)*l - 1 + Real.exp (-(Real.sqrt (1+s)*l)) := by
  have he := Real.sq_sqrt hs.le
  have hh := Real.sqrt_pos.mpr hs
  have hz := mul_nonneg hh.le hl
  rcases lt_trichotomy s 0 with hn|heq|hp
  · rw [G_neg hs hn hl hh he]
    exact H_le hh (by nlinarith) hz
  · subst s
    simp [G,time]
  rw [G_pos hp hl hh he]
  exact H_le (inv_pos.mpr hh) (inv_lt_one_of_one_lt₀ (by nlinarith)) hz

end Planar.FSG
