import ZVBase
import JGTVOffset
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Dimension ND Ref BP BL HG HI JGTV
variable {n : ℕ} {s u v a b r y d k : ℝ} {f g : Space n → ℝ}
  {z : Space n} {W : Set (Space n)} {H : ℝ → Set (Space n)}


theorem trial (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hu : 0<u) (h₁ : 2*u≤1/4) (h₂ : -s*(2*u)≤1/2)
    (hW : PR.Solid W) (h₀ : 0 ∈ W) (z : Space n)
    (hH : ∀ y>0, H y=shell W z (T s y+2*u))
    (hb : volume.real W≤b) :
    (∀ y>0, IsCompact (H y)) ∧
    IntegrableOn (loss f H) (Ioi 0) ∧ IntegrableOn (diff f H) (Ioi 0) ∧
    ∃ g, Law s g ∧ BL.mean g = Center.mu n s ∧
      2*BL.tv f g ≤ M f*((∫ y in Ioi 0, loss f H y) +
        |∫ y in Ioi 0, diff f H y| + 2*(4*b*2^(n+1))*u^(n+1)) := by
  let d := BP.time (-s) (2*u)
  obtain ⟨hd,ht⟩ := inverse_offset (show 0≤2*u by positivity)
    (show -s*(2*u)<1 by linarith only [h₂])
  obtain ⟨g,r,hg,he,hr,hpos,hneg⟩ := comparison hf hn hs one_pos hW h₀ z d
  let U := HI.slice g (M f/r)
  have hslice (y : ℝ) (hy : -d < y) : U y = shell W z (T s y+2*u) := by
    simpa only [d,ht,one_mul] using hpos y hy
  have hm (y : ℝ) (hy : 0<y) : U y=H y :=
    (hslice y ((neg_nonpos.mpr hd).trans_lt hy)).trans (hH y hy).symm
  have hL : EqOn (loss f U) (loss f H) (Ioi 0) := by
    intro y hy;rw [loss,loss,hm y hy]
  have hD : EqOn (diff f U) (diff f H) (Ioi 0) := by
    intro y hy;rw [diff,diff,hm y hy]
  obtain ⟨hi,hj,hk⟩ := whole hf hg hr
  refine ⟨fun y hy => (hH y hy).symm ▸ shell_compact hW _ _,
    hi.integrableOn.congr_fun hL measurableSet_Ioi,
    hj.integrableOn.congr_fun hD measurableSet_Ioi,g,hg,he,
    hk.trans (mul_le_mul_of_nonneg_left ?_ hf.M_eq.1.le)⟩
  let C := 4*b*2^(n+1)*u^(n+1)
  have hspl (p : ℝ → ℝ) (hp : Integrable p) (hp' : ∀ y<0, |p y|=loss f U y) :
      (∫ y, p y) ≤ C + ∫ y in Ioi 0, p y := by
    have ha : (2*u)^n*volume.real W*(Real.exp d-1) ≤ C := by
      apply le_trans (mul_le_mul_of_nonneg_left (offset_le (by positivity) h₁ h₂)
        (mul_nonneg (by positivity) hW.pos.le))
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (by positivity : 0≤(2*u)^n)) (by positivity : 0≤4*(2*u)))
      unfold C;rw [mul_pow,pow_succ,pow_succ];exact le_of_eq (by ring)
    refine le_trans (split_height hd hp ?_ ?_) (add_le_add ha le_rfl)
    · intro y hy
      have hy' := hy.trans_le (neg_nonpos.mpr hd)
      have hh := hp' y hy'
      change |p y|=Real.exp (-y)*delta (slice f (M f) y) (slice g (M f/r) y) at hh
      rw [no_above hf hy',hneg y hy,delta_empty] at hh
      simpa using hh
    intro y hy
    apply (le_abs_self _).trans
    rw [hp' y hy.2,loss,hslice y hy.1,show level f y=∅ from no_above hf hy.2,
      delta_symm,delta_empty]
    have hu' : 0 < T s y+2*u := by
      have h := T_strict s hy.1
      rw [reflect,ht] at h
      linarith only [h]
    have hv : T s y+2*u ≤ 2*u := by
      have h := T_strict s hy.2
      rw [T_zero] at h
      exact add_le_of_nonpos_left h.le
    rw [shell_vol _ _ hu'.le,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu'.le hv _) hW.pos.le) (Real.exp_pos _).le
  have hdiff (y : ℝ) (hy : y<0) : |diff f U y|=loss f U y := by
    rw [diff,loss,show level f y=∅ from no_above hf hy,delta_symm,delta_empty,
      abs_mul,abs_of_pos (Real.exp_pos _),measureReal_empty,zero_sub,abs_neg,
      abs_of_nonneg measureReal_nonneg]
  have hl := hspl _ hi (fun y _ => abs_of_nonneg (mul_nonneg
    (Real.exp_pos _).le (delta_nn _ _)))
  have hp := hspl _ hj hdiff
  have hn' := hspl _ hj.neg (fun y hy => (abs_neg _).trans (hdiff y hy))
  rw [show (-(diff f U))=(fun y => -diff f U y) by rfl,integral_neg,integral_neg] at hn'
  rw [←setIntegral_congr_fun measurableSet_Ioi hL,←setIntegral_congr_fun measurableSet_Ioi hD]
  have hdp := le_abs_self (∫ y in Ioi 0, diff f U y)
  have hdn := neg_le_abs (∫ y in Ioi 0, diff f U y)
  rcases le_total 0 (∫ y, diff f U y) with h|h
  · rw [abs_of_nonneg h];unfold C at hl hp;linarith only [hl,hp,hdp]
  rw [abs_of_nonpos h];unfold C at hl hn';linarith only [hl,hn',hdn]

end Planar.ZV
