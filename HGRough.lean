import HGNormalized

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

/-- Explicit version of the levelwise approximation, allowing arbitrary
calibrating levels a<b, offset c, scale k, and vertex z. -/
theorem rough (hf : Law s f) (hc : 0 ≤ c) (hk : 0<k) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (ht : t ∈ BP.interval s)
    (hab : a<b) :
    let H := body s f k c z
    delta (BP.K s f t) (shell (H b) z (k*(t+c))) ≤
      |volume.real (BP.K s f t) - (k*(t+c))^n * volume.real (H b)| +
      4 * (k*(b+c)*(t+b)/(b-a))^n * delta (H a) (H b) := by
  intro H
  have hp := mul_pos hk (add_pos_of_pos_of_nonneg ht.1 hc)
  have he : k*(t+c)*ratio a b c t=k*(b+c)*(t+b)/(b-a) := by
    have hu := sub_pos.mpr hab
    have ht' := add_pos_of_pos_of_nonneg ht.1 hc
    rw [ratio]
    field_simp
    ring
  have hm : shell (H t) z (k*(t+c)) = BP.K s f t := shell_body f hk hc z ht
  rw [← hm,delta_shell _ _ _ hp,shell_vol _ _ hp.le,← mul_sub,abs_mul,abs_of_pos (pow_pos hp _)]
  apply (mul_le_mul_of_nonneg_left (normalized hf hc hk z ha hb ht hab) (pow_pos hp n).le).trans
  rw [mul_add,← he,mul_pow (k*(t+c)) (ratio a b c t)]
  unfold H
  exact le_of_eq (by ring)

end Planar.HG
