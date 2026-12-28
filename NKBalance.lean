import JGTVOffset
import LBBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

open JGTV HI HG
variable {n : ℕ} {f g : Space n → ℝ}

def bal (U V : Set (Space n)) :=
  (delta U V + |volume.real U - volume.real V|)/2

theorem bal_eq (U V : Set (Space n)) (hU : IsCompact U) (hV : IsCompact V) :
    bal U V = max (volume.real U) (volume.real V) - volume.real (U ∩ V) := by
  have h₁ := measureReal_diff_add_inter (μ:=volume) hV.measurableSet hU.measure_lt_top.ne
  have h₂ := measureReal_diff_add_inter (μ:=volume) hU.measurableSet hV.measure_lt_top.ne
  rw [inter_comm V U] at h₂
  unfold bal delta
  rcases le_total (volume.real U) (volume.real V) with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

theorem bal_empty (U : Set (Space n)) : bal ∅ U = volume.real U := by
  rw [bal,delta_symm,delta_empty,measureReal_empty,zero_sub,abs_neg,abs_of_nonneg measureReal_nonneg]
  ring

theorem layer_mass_eq (ha : 0<a) (hf : Law s f) :
    Integrable (fun y => volume.real (HI.slice f a y) * (a * Real.exp (-y))) ∧
    (∫ y, volume.real (HI.slice f a y) * (a * Real.exp (-y))) = 1 := by
  have he : (fun y => volume.real (HI.slice f a y) * (a * Real.exp (-y))) =
      (fun y => ∫ x, PR.layer a f (y,x)) := by
    funext y
    have hc : IsCompact (HI.slice f a y) := hf.compact_ge (mul_pos ha (Real.exp_pos _))
    rw [← smul_eq_mul,← integral_indicator_const _ hc.measurableSet]
    rfl
  have hi := height_prod ha hf
  rw [he,← integral_prod _ hi,integral_prod_symm _ hi]
  refine ⟨hi.integral_prod_left,?_⟩
  simp only [(height_fiber ha hf _).2,hf.mass]

def pooled (a r : ℝ) (f g : Space n → ℝ) (y : ℝ) :=
  bal (HI.slice f a y) (HI.slice g (a/r) y) * (a*Real.exp (-y))

theorem balanced_tv (ha : 0<a) (hr : 0<r) (hf : Law s f) (hg : Law s g) :
    Integrable (pooled a r f g) ∧ tv f g ≤ ∫ y, pooled a r f g y := by
  have hh := div_pos ha hr
  obtain ⟨hi,he⟩ := layer_mass_eq ha hf
  obtain ⟨hj,hj'⟩ := layer_mass_eq hh hg
  let L := fun y => volume.real (HI.slice f a y) * (a * Real.exp (-y)) -
    r * (volume.real (HI.slice g (a/r) y) * (a/r * Real.exp (-y)))
  have hL : Integrable L := hi.sub (hj.const_mul _)
  have h₀ : |r-1| ≤ ∫ y, |L y| := by
    have hw : (∫ y, L y) = 1-r := by
      unfold L
      rw [integral_sub hi (hj.const_mul _),integral_const_mul,
        he,hj',mul_one]
    rw [abs_sub_comm,← hw]
    exact abs_integral_le_integral_abs
  have hp : Integrable (fun p => |PR.layer a f p-r*PR.layer (a/r) g p|)
      (volume.prod volume) :=
    ((height_prod ha hf).sub ((height_prod hh hg).const_mul r)).abs
  have hs : Integrable (scaled a r f g) := hp.integral_prod_left
  have hq : pooled a r f g = fun y => (scaled a r f g y + |L y|)/2 := by
    funext y
    have hl : L y = (volume.real (HI.slice f a y)-volume.real (HI.slice g (a/r) y)) *
        (a*Real.exp (-y)) := by
      unfold L
      field_simp
      ring
    rw [pooled,bal,scaled_slice ha hr hf hg,hl,abs_mul,
      abs_of_pos (mul_pos ha (Real.exp_pos _))]
    ring
  rw [hq]
  refine ⟨(hs.add hL.abs).div_const _,?_⟩
  rw [integral_div,integral_add hs hL.abs]
  have hm : (∫ x, |f x-r*g x|) ≤ ∫ y, scaled a r f g y := by
    unfold scaled
    rw [← integral_prod _ hp,integral_prod_symm _ hp]
    refine integral_mono ((hf.integrable.sub (hg.integrable.const_mul _)).abs)
      hp.integral_prod_right ?_
    intro x
    have h₁ := height_fiber ha hf x
    have h₂ := height_fiber hh hg x
    have hx : (∫ y, PR.layer a f (y,x)-r*PR.layer (a/r) g (y,x)) = f x-r*g x := by
      rw [integral_sub h₁.1 (h₂.1.const_mul _),integral_const_mul,h₁.2,h₂.2]
    exact (congrArg abs hx.symm).le.trans abs_integral_le_integral_abs
  have h₁ : Integrable (fun x => f x-r*g x) := hf.integrable.sub (hg.integrable.const_mul r)
  have h₂ : Integrable (fun x => |r-1| * g x) := hg.integrable.const_mul _
  have h : (∫ x, |f x-g x|) ≤ ∫ x, |f x-r*g x| + |r-1| * g x := by
    apply integral_mono ((hf.integrable.sub hg.integrable).abs) (h₁.abs.add h₂)
    intro x
    have hy := abs_sub_le (f x) (r*g x) (g x)
    rw [show r*g x-g x=(r-1)*g x by ring,abs_mul,abs_of_nonneg (hg.nonneg x)] at hy
    exact hy
  rw [integral_add h₁.abs h₂,integral_const_mul,hg.mass] at h
  rw [tv]
  linarith only [h,h₀,hm]

end Planar.NK
