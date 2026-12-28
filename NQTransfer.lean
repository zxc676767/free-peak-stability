import NCLimits
import NLTV
import JIEssential

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

def gap (s u v : ℝ) (f : Space n → ℝ) (y : ℝ) :=
  |JS.diff n (profile s f) (lifted s u v f) y|

theorem gap_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) :
    IntegrableOn (gap s u v f) (Ioi 0) :=
  (diff_zero hs (profile_arc hf hn) (lifted_arc hn hs h hf)).1.abs

theorem gap_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) (hy : 0<y) :
    gap s u v f y = HG.delta (level f y) (prediction s u v f y) * (M f*Real.exp (-y)) := by
  have hp := pred_compact hf h.lo h.hi y
  have hl := hf.level_compact y
  rw [gap,JS.diff,profile_pow hf hn,lifted_pow hn hs h hf hy,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (Real.exp_pos _),abs_of_pos hf.M_eq.1]
  rcases order hn hf hc hy with ⟨hi,hr⟩ | ⟨hi,hr⟩
  · rw [nested_delta hl hp hi,abs_of_nonneg (sub_nonneg.mpr
      (measureReal_mono hi hp.measure_lt_top.ne))]
    ring
  rw [HG.delta_symm,nested_delta hp hl hi,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (measureReal_mono hi hl.measure_lt_top.ne))]
  ring

theorem gap_transfer (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    JGTV.scaled (M f) (ratioM s u v f) f (recon s u v f) =ᵐ[volume]
       (Ioi 0).indicator (gap s u v f) := by
  obtain ⟨hg,_,he⟩ := reconstruct hn hs hf h.lo h.hi
  have ha := hf.M_eq.1
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff];simp] with y hy
  rw [JGTV.scaled_slice ha (ratio_pos hn hs h hf) hf hg,ratioM,div_div_cancel₀ ha.ne']
  rcases lt_or_gt_of_ne hy with hy|hy
  · rw [JGTV.no_above hf hy,JGTV.no_above hg hy,HG.delta_empty,
      measureReal_empty,zero_mul,indicator_of_not_mem
        (show y ∉ Ioi (0:ℝ) from not_lt.mpr hy.le)]
  change HG.delta (level f y) (level (recon s u v f) y) * _ = _
  rw [he y hy,indicator_of_mem (show y∈Ioi (0:ℝ) from hy),gap_eq hn hs h hf hc hy]

theorem tv_gap (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) :
    BL.tv f (recon s u v f) ≤ ∫ y in Ioi (0:ℝ), gap s u v f y := by
  have hg := (reconstruct hn hs hf h.lo h.hi).1
  have he := (JGTV.scaled_tv hf.M_eq.1 (ratio_pos hn hs h hf) hf hg).2
  rwa [integral_congr_ae (gap_transfer hn hs h hf hc),integral_indicator measurableSet_Ioi] at he

end Planar.NQ
