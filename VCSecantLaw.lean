import VCSecant

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def scale (n : ℕ) (s : ℝ) := spread s * (2 * coef n s 1 + 2 * coef n s 2 + 2 * coef n s 3)

theorem coef_three (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    0 < coef n s 1 ∧ 0 < coef n s 2 ∧ 0 < coef n s 3 :=
  ⟨coef_pos hn hs one_pos,coef_pos hn hs (by norm_num),coef_pos hn hs (by norm_num)⟩

theorem scale_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : 0 < scale n s := by
  obtain ⟨h₁,h₂,h₃⟩ := coef_three hn hs
  exact mul_pos (zero_lt_one.trans_le (spread_ge s)) (by positivity)

theorem bound (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f) (hg : Law s g)
    (ha : Arc s F) (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hb : Arc s G) (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n)
    (hc : Bends s (fun x => F x-G x))
    (he : mean f = mean g) (hx : 0 < x) :
    F x-G x ≤ scale n s * TS.deficit n s f * (1+T s x) := by
  have hd : 0 ≤ TS.deficit n s f := sub_nonneg.mpr (hf.moments hn hs).2.2
  obtain ⟨h₁,h₂,h₃⟩ := coef_three hn hs
  have hh := fun t (ht : 0 < t) => law_diff hn hs hf hg ha hF hb hG he ht
  unfold scale
  rw [mul_assoc (spread s)]
  exact extrapolate hc (by positivity)
    ((hh _ one_pos).trans (mul_le_mul_of_nonneg_right (by linarith) hd))
    ((hh _ (by norm_num)).trans (mul_le_mul_of_nonneg_right (by linarith) hd))
    ((hh _ (by norm_num)).trans (mul_le_mul_of_nonneg_right (by linarith) hd)) hx

end Planar.V.Cmp
