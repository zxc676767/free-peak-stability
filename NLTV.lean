import NLResult
import NATest
import JGTVSlice
import FLGauge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NL
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}

open HI
theorem scale_height (ha : 0<a) (hr : 0<r) (hf : Law s f) (hg : Law s g) :
    (∫ x, |f x-r*g x|) ≤ ∫ y, JGTV.scaled a r f g y := by
  have hh := div_pos ha hr
  have hp : Integrable (fun p => |PR.layer a f p-r*PR.layer (a/r) g p|)
      (volume.prod volume) :=
    ((height_prod ha hf).sub ((height_prod hh hg).const_mul r)).abs
  unfold JGTV.scaled
  rw [← integral_prod _ hp,integral_prod_symm _ hp]
  refine integral_mono ((hf.integrable.sub (hg.integrable.const_mul _)).abs)
    hp.integral_prod_right ?_
  intro x
  have h₁ := height_fiber ha hf x
  have h₂ := height_fiber hh hg x
  have he : (∫ y, PR.layer a f (y,x)-r*PR.layer (a/r) g (y,x)) = f x-r*g x := by
    rw [integral_sub h₁.1 (h₂.1.const_mul _),integral_const_mul,h₁.2,h₂.2]
  exact (congrArg abs he.symm).le.trans abs_integral_le_integral_abs


theorem mass_compare (hf : Law s f) (hg : Law s g) (r : ℝ) :
    |r-1| ≤ ∫ x, |f x-r*g x| := by
  have he : (∫ x, f x-r*g x) = 1-r := by
    rw [integral_sub hf.integrable (hg.integrable.const_mul _),integral_const_mul,
      hf.mass,hg.mass,mul_one]
  rw [abs_sub_comm,← he]
  exact abs_integral_le_integral_abs

theorem transfer (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) (hg : Law s g)
    (he : ∀ y>0, level g y = prediction s u v f y) :
    (∫ x, |f x-M f/M g*g x|) ≤ JS.residual s u v f := by
  have ha := hf.M_eq.1
  have hr := div_pos hf.M_eq.1 hg.M_eq.1
  have hi := (JGTV.scaled_tv ha hr hf hg).1
  have ip : Integrable (penalty s u v f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (diff_zero hs h.first h.second).1.abs
  have hdom : ∀ᵐ y, JGTV.scaled (M f) (M f/M g) f g y ≤ penalty s u v f y := by
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 from by rw [ae_iff];simp] with y hy
    rw [JGTV.scaled_slice ha hr hf hg,div_div_cancel₀ ha.ne',penalty]
    rcases lt_or_gt_of_ne hy with hy|hy
    · rw [JGTV.no_above hf hy,JGTV.no_above hg hy,HG.delta_empty,
        measureReal_empty,zero_mul,indicator_of_not_mem
          (show y ∉ Ioi (0:ℝ) from not_lt.mpr hy.le)]
    change HG.delta (level f y) (level g y) * _ ≤ _
    rw [he y hy,indicator_of_mem (show y∈Ioi (0:ℝ) from hy),JS.diff,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left (point_bound hn hf h hy) (Real.exp_pos (-y)).le]
  refine (scale_height ha hr hf hg).trans ((integral_mono_ae hi ip hdom).trans ?_)
  rw [penalty,integral_indicator measurableSet_Ioi]
  exact integral_mono (diff_zero hs h.first h.second).1.abs (JS.weight_int hs h.first h.second)
    (fun y => le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))

theorem tv_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) :
    BL.tv f (recon s u v f) ≤ JS.residual s u v f ∧
    |M f/M (recon s u v f)-1| ≤ JS.residual s u v f := by
  obtain ⟨hg,_,he⟩ := reconstruct hn hs hf h.left h.right
  have hd := transfer hn hs hf h hg he
  exact ⟨(JGTV.normalize_tv hf hg _).trans hd,(mass_compare hf hg _).trans hd⟩

theorem dist_le (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f) (hg : Law s g) :
    |FP.dist s f - FP.dist s g| ≤ BL.tv f g := by
  have hl {f g : Space n → ℝ} (hf : Law s f) (hg : Law s g) :
      FP.dist s f - BL.tv f g ≤ FP.dist s g := by
    apply FP.lower hg hn hs
    intro h hh he
    exact sub_le_iff_le_add'.mpr ((FP.upper hh he).trans (FL.triangle hf hg hh))
  have hm := hl hg hf
  rw [FL.tv_symm] at hm
  rw [abs_le]
  constructor <;> linarith only [hm,hl hf hg]

theorem dist_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (h : Cross s u v (profile s f) (secant s u v f)) :
    |FP.dist s f - FP.dist s (recon s u v f)| ≤ JS.residual s u v f :=
  (dist_le hn hs hf (reconstruct hn hs hf h.left h.right).1).trans (tv_bound hn hs hf h).1

theorem near_bound (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    ∃ C>0, ∀ᶠ f in near n s, Law s (recon s u v f) ∧
      BL.tv f (recon s u v f) ≤ C * V.errorV s f ∧
      |M f/M (recon s u v f)-1| ≤ C * V.errorV s f ∧
      |FP.dist s f - FP.dist s (recon s u v f)| ≤ C * V.errorV s f := by
  obtain ⟨C,hC,hb⟩ := JS.near_bound hn hs h
  refine ⟨C,hC,?_⟩
  filter_upwards [near_data n s,near_cross hn hs h,hb] with f hf h₁ h₂
  have htv := tv_bound hn hs hf.1 h₁.2.2
  exact ⟨(reconstruct hn hs hf.1 h.lo h.hi).1,htv.1.trans h₂.2.1,htv.2.trans h₂.2.1,
    (dist_bound hn hs hf.1 h₁.2.2).trans h₂.2.1⟩

end Planar.NL
