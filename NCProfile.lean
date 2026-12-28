import NAResult
import NLResult
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def ratioM (s u v : ℝ) (f : Space n → ℝ) := M f / M (recon s u v f)
def lifted (s u v : ℝ) (f : Space n → ℝ) := fun x =>
  (ratioM s u v f)^(1/(n:ℝ))*profile s (recon s u v f) x

theorem ratio_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hf : Law s f) :
    0 < ratioM s u v f := div_pos hf.M_eq.1 (reconstruct hn hs hf h.lo h.hi).1.M_eq.1

theorem lifted_arc (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hf : Law s f) :
    CX.Arc s (lifted s u v f) :=
  (profile_arc (reconstruct hn hs hf h.lo h.hi).1 hn).mul
    (Real.rpow_pos_of_pos (ratio_pos hn hs h hf) _)

theorem lifted_mom (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) (hf : Law s f) :
    BP.moment n (lifted s u v f) 0 = ratioM s u v f ∧
    BP.avg n (lifted s u v f) = BL.mean (recon s u v f) ∧
    BP.var n (lifted s u v f) = BL.variance (recon s u v f) := by
  have hg := (reconstruct hn hs hf h.lo h.hi).1
  have hm := profile_mom hg hn hs
  have hp := ratio_pos hn hs h hf
  have ht := Real.rpow_pos_of_pos hp (1/(n:ℝ))
  unfold lifted
  rw [BP.moment_scale,BP.avg_scale _ _ ht,BP.var_scale _ _ ht,
    CX.rroot hp.le hn,profile_mass hg hn,mul_one]
  exact ⟨rfl,hm.1.symm,hm.2.symm⟩

theorem lifted_pow (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hy : 0<y) :
    lifted s u v f y ^ n = M f * volume.real (prediction s u v f y) := by
  obtain ⟨hg,_,he⟩ := reconstruct hn hs hf h.lo h.hi
  rw [lifted,mul_pow,CX.rroot (ratio_pos hn hs h hf).le hn,profile_pow hg hn,he y hy,
    ratioM,←mul_assoc,div_mul_cancel₀ _ hg.M_eq.1.ne']

theorem split_abs (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Law s f) (hc : Cross s u v (profile s f) (secant s u v f)) (hy : 0<y) :
    |JS.diff n (profile s f) (lifted s u v f) y| + |JS.diff n (lifted s u v f) (secant s u v f) y|
      = |JS.diff n (profile s f) (secant s u v f) y| := by
  have hp := pred_compact hf h.lo h.hi y
  have hl := hf.level_compact y
  have he := rad_pow hn hf (prediction s u v f y)
  simp only [JS.diff,abs_mul,lifted_pow hn hs h hf hy,profile_pow hf hn]
  rw [←mul_add]
  congr 1
  rcases order hn hf hc hy with ⟨hi,hr⟩ | ⟨hi,hr⟩
  · have h₁ := mul_le_mul_of_nonneg_left (measureReal_mono (μ:=volume) hi hp.measure_lt_top.ne) hf.M_eq.1.le
    have h₂ := he.ge.trans (pow_le_pow_left₀
      (Real.rpow_nonneg (mul_nonneg hf.M_eq.1.le measureReal_nonneg) _) hr n)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    ring
  · have h₁ := mul_le_mul_of_nonneg_left (measureReal_mono (μ:=volume) hi hl.measure_lt_top.ne) hf.M_eq.1.le
    have h₂ := (pow_le_pow_left₀ (hc.second.pos y hy).le hr n).trans_eq he
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
    ring
end Planar.NC
