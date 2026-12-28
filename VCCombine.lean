import VCSecond
import VCEnvelope
import VCSecantLaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def boundC (n : ℕ) (s : ℝ) := weight n s * scale n s

theorem boundC_pos (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    0 < boundC n s := mul_pos (weight_pos hn hs) (scale_pos hn hs)

theorem sup_bound (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f) (hg : Law s g)
    (ha : Arc s F) (hF : ∀ t > 0, tilt (sampling f) (information f) t = F t ^ n)
    (hb : Arc s G) (hG : ∀ t > 0, tilt (sampling g) (information g) t = G t ^ n)
    (hc : Bends s (fun x => F x-G x))
    (he : mean f = mean g) (x : ℝ) :
    -BL.diff n F G x ≤ boundC n s * TS.deficit n s f := by
  letI := hf.sampling_prob
  have hd : 0 ≤ TS.deficit n s f := sub_nonneg.mpr (hf.moments hn hs).2.2
  by_cases hx : 0 < x
  · have hp := p_bound (μ:=sampling f) (info_meas hf) x
    rw [p,hF x hx] at hp
    rw [BL.diff,if_pos hx,← mul_neg,neg_sub,boundC,mul_assoc]
    exact lift_envelope hn hs hx (ha.pos _ hx).le (hb.pos _ hx).le
      (mul_nonneg (scale_pos hn hs).le hd) (bound hn hs hf hg ha hF hb hG hc he hx) hp
  rw [BL.diff,if_neg hx,neg_zero]
  exact mul_nonneg (boundC_pos hn hs).le hd

theorem combined (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hf : Law s f) (hg : Law s g)
    (hc : 0 ≤ c) (hp : ProfileOf g (BP.high s c)) (he : mean f = mean g) :
    (∀ x > 0, V.lift f x - V.lift g x ≤ boundC n s * TS.deficit n s f) ∧
    (∃ a b : ℝ, a ≤ b ∧
      (∫ x in Ioi (0:ℝ), |(x-a)*(x-b)*(V.lift f x - V.lift g x)|) =
      variance g - variance f) ∧
    V.tv (V.lift f) (V.lift g)^3 ≤
      128*(boundC n s)^2 * (TS.deficit n s f)^2 * (variance g - variance f) := by
  obtain ⟨k,hk,ht⟩ := profile_scale hg hn hs (high_arc s hc) hp
  obtain ⟨F,hF,hv⟩ := info_arc hf hn
  let G := fun x => k * BP.high s c x
  have ha : Arc s G := (high_arc s hc).mul hk
  have hd := diff_eq hf hg hv ht
  obtain ⟨hd',hi,hq⟩ := second hf hg hn hs he hd
  obtain ⟨a,b,hp'⟩ := pattern hn hF ha (upper_cross hF c k) hd'
  have ub := sup_bound hn hs hf hg hF hv ha ht (bends hF k c) he
  have hnn : 0 ≤ TS.deficit n s f := sub_nonneg.mpr (hf.moments hn hs).2.2
  refine ⟨?_,⟨a,b,hp'.ab,?_⟩,?_⟩
  · intro x hx
    have hh := ub x
    simp only [BL.diff,if_pos hx,mul_sub,neg_sub,G] at hh
    simp only [V.lift,p,hv x hx,ht x hx]
    exact hh
  · rw [← hq,← product_mass hd' hi hp',← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    by_cases h : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h),hx]
      simp only [abs_mul,abs_sub_comm (V.lift g x)]
    rw [indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from h),BL.diff,if_neg h,mul_zero,abs_zero]
  rw [diff_tv hf hg hv ht,← hq]
  exact (cubic hp' hd' hi (mul_nonneg (boundC_pos hn hs).le hnn) ub).trans_eq (by ring)

end Planar.V.Cmp
