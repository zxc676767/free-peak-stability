import LWResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

def unit (A : Set (Space n)) := shell A 0 (rad A)⁻¹
def scale (A B : Set (Space n)) (t : ℝ) := t*rad A+(1-t)*rad B
def ratio (A B : Set (Space n)) (t : ℝ) := t*rad A/scale A B t

theorem scale_pos (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    0<scale A B t := by
  rcases ht.1.eq_or_lt with e|h
  · rw [scale,← e,zero_mul,zero_add,sub_zero,one_mul]
    exact rad_pos hb
  exact add_pos_of_pos_of_nonneg (mul_pos h (rad_pos ha))
    (mul_nonneg (sub_nonneg.mpr ht.2) (rad_pos hb).le)

theorem unit_solid (ha : PR.Solid A) : PR.Solid (unit A) := by
  simpa only [unit,shell,dilate,hom,zero_add,smul_zero,add_zero] using
    ha.dilation 0 (inv_pos.mpr (rad_pos ha))

theorem unit_volume (hn : 0<n) (ha : PR.Solid A) : volume.real (unit A)=1 := by
  rw [unit,shell_vol A _ (inv_pos.mpr (rad_pos ha)).le,inv_pow,
    rad_pow A hn,inv_mul_cancel₀ ha.pos.ne']

theorem ratio_pair (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    scale A B t*ratio A B t=t*rad A ∧ scale A B t*(1-ratio A B t)=(1-t)*rad B := by
  have h := scale_pos ha hb ht
  have h₁ := mul_div_cancel₀ (t*rad A) h.ne'
  refine ⟨h₁,?_⟩
  rw [ratio,mul_sub,mul_one,h₁,scale]
  ring

theorem ratio_mem (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    ratio A B t ∈ Icc (0:ℝ) 1 := by
  have hp := scale_pos ha hb ht
  exact ⟨div_nonneg (mul_nonneg ht.1 (rad_pos ha).le) hp.le,
    (div_le_one hp).mpr (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ht.2) (rad_pos hb).le))⟩

theorem ratio_min (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    scale A B t*min (ratio A B t) (1-ratio A B t)=min (t*rad A) ((1-t)*rad B) := by
  obtain ⟨hl,hr⟩ := ratio_pair ha hb ht
  rw [mul_min_of_nonneg _ _ (scale_pos ha hb ht).le,hl,hr]

theorem expand_mix (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    JS.mix A B t =
      shell (JS.mix (unit A) (unit B) (ratio A B t)) 0 (scale A B t) := by
  obtain ⟨hl,hr⟩ := ratio_pair ha hb ht
  have hxy (x y : Space n) :
      (0:Space n) + scale A B t • (ratio A B t • ((0:Space n)+(rad A)⁻¹ • x) +
        (1-ratio A B t) • ((0:Space n)+(rad B)⁻¹ • y)) =
      t • x+(1-t) • y := by
    simp only [zero_add]
    rw [smul_add,smul_smul,smul_smul (scale A B t),hl,hr,mul_smul,mul_smul (1-t),
      smul_inv_smul₀ (rad_pos ha).ne',smul_inv_smul₀ (rad_pos hb).ne']
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩,hxy x y⟩
  rintro _ ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(hxy x y).symm⟩

theorem expand_rad (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B) (ht : t∈Icc (0:ℝ) 1) :
    rad (JS.mix A B t) =
      scale A B t * rad (JS.mix (unit A) (unit B) (ratio A B t)) := by
  have hp := scale_pos ha hb ht
  rw [expand_mix ha hb ht,rad,shell_vol _ _ hp.le,
      Real.mul_rpow (pow_nonneg hp.le _) measureReal_nonneg,one_div,
      Real.pow_rpow_inv_natCast hp.le hn.ne',rad,one_div]

end Planar.LW
