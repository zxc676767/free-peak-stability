import VCRatio

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def line (n : ℕ) (s x : ℝ) := (normC n s)^(1/(n:ℝ))*T s x

theorem line_pos (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) : 0 < line n s x :=
  mul_pos (Real.rpow_pos_of_pos (tilted_exact hs).1 _) (T_pos s hx)

theorem root_ratio (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hx : 0 < x) :
    V.lift f x/ref n s x = (F x/line n s x)^n := by
  rw [ref_eq hs hx,ND.reference_density hs hx,V.lift,p,hF x hx,
    mul_div_mul_left _ _ (Real.exp_pos _).ne',div_pow,line,mul_pow,rroot (tilted_exact hs).1.le hn]

theorem abs_pow (hn : 0 < n) (hx : 0 ≤ x) : |x-1| ≤ |x^n-1| := by
  rcases le_total 1 x with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact le_trans (sub_le_sub (le_self_pow₀ e hn.ne') le_rfl) (le_abs_self _)
  rw [abs_of_nonpos (sub_nonpos.mpr e),neg_sub,abs_sub_comm]
  exact le_trans (sub_le_sub le_rfl (pow_le_of_le_one hx e hn.ne')) (le_abs_self _)

def coef (n : ℕ) (s x : ℝ) :=
  (2 * TS.best n s / side (ref n s) x) * line n s x

theorem coef_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hx : 0 < x) : 0 < coef n s x :=
  mul_pos (div_pos (mul_pos (by norm_num) (TS.best_pos hn hs))
    (side_pos (ref_int hs) (fun _ => ref_pos hs) hx)) (line_pos hs hx)

theorem root_error (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f)
    (ha : Arc s F) (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hx : 0 < x) :
    |F x - line n s x| ≤ coef n s x * TS.deficit n s f := by
  have hp := line_pos hs hx
  have hi := side_pos (ref_int hs) (fun _ => ref_pos hs) hx
  have he := law_point hf hn hs hx
  rw [root_ratio hn hs hF hx,← le_div_iff₀ hi] at he
  have hr := (abs_pow hn (div_nonneg (ha.pos x hx).le hp.le)).trans he
  have hz := mul_le_mul_of_nonneg_right hr hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hz
  exact hz.trans_eq (by unfold coef; ring)

theorem law_diff (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f) (hg : Law s g)
    (ha : Arc s F) (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hb : Arc s G) (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n)
    (he : mean f = mean g) (hx : 0 < x) :
    |F x-G x| ≤ 2 * coef n s x * TS.deficit n s f := by
  have hl := root_error hn hs hf ha hF hx
  have hr := root_error hn hs hg hb hG hx
  rw [show TS.deficit n s g = TS.deficit n s f by rw [TS.deficit,TS.deficit,he]] at hr
  rw [abs_sub_comm (G x)] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans_eq (by ring))

end Planar.V.Cmp
