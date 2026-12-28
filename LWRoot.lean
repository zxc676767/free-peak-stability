import LWBase

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LW
open Dimension ND BL HG

variable {n : ℕ} {r x y d a b t C D : ℝ}
  {A B : Set (Space n)} {w : Space n}

theorem enter (cb : Convex ℝ B) (ht : 0≤t) (ht' : t≤1/2) :
    ∀ p∈JS.mix A B (1/2), ∀ y∈B, (2*t) • p + (1-2*t) • y ∈ JS.mix A B t := by
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ y hy
  have hp : 0<1-t := by linarith
  have he := cb hb hy (div_nonneg ht hp.le)
    (div_nonneg (show 0≤1-2*t by linarith) hp.le)
    (by rw [← add_div,show t+(1-2*t)=1-t by ring,div_self hp.ne'])
  refine ⟨_,⟨a,ha,rfl⟩,_,⟨_,he,rfl⟩,?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  module

theorem root_left (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : volume.real A=1) (hw : volume.real B=1) (ht : 0≤t) (ht' : t≤1/2) :
    2*t*(rad (JS.mix A B (1/2))-1) ≤ rad (JS.mix A B t)-1 := by
  have hm := JS.mix_lb hn ha hb hv hw
    (show (1/2:ℝ)∈Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩)
  have he := ND.bm hn (mix_compact ha hb (1/2)) hb.compact (mix_compact ha hb t)
    (mix_convex ha hb (1/2)) hb.convex (mix_convex ha hb t)
    (zero_lt_one.trans_le hm) hb.pos (show 0≤2*t by positivity)
    (show 0≤1-2*t by linarith) (by ring) (enter hb.convex ht ht')
  rw [hw,Real.one_rpow,mul_one] at he
  unfold rad
  linarith only [he]

/-- Volume radii interpolate linearly, so a single midpoint estimate
controls all mixing weights at once. -/
theorem root_all (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : volume.real A=1) (hw : volume.real B=1)
    (ht : t∈Icc (0:ℝ) 1) :
    2*min t (1-t)*(rad (JS.mix A B (1/2))-1) ≤ rad (JS.mix A B t)-1 := by
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]
    exact root_left hn ha hb hv hw ht.1 (by linarith)
  rw [min_eq_right h,mix_comm A B t,mix_comm A B (1/2),show (1-1/2:ℝ)=1/2 by norm_num]
  exact root_left hn hb ha hw hv (sub_nonneg.mpr ht.2) (by linarith)

def coeff (n : ℕ) (C : ℝ) := max (C^2) 4 * 2^n / 2

theorem coeff_pos (n : ℕ) (C : ℝ) : 0 < coeff n C := by unfold coeff;positivity

theorem all_of_mid (hn : 0<n) (ha : PR.Solid A) (hb : PR.Solid B)
    (hv : volume.real A=1) (hw : volume.real B=1) (hd : 0≤d) (hd' : d≤2)
    (h : d ≤ C * Real.sqrt (volume.real (JS.mix A B (1/2))-1))
    (ht : t∈Icc (0:ℝ) 1) :
    min t (1-t)*d^2 ≤ coeff n C*(rad (JS.mix A B t)-1) := by
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have h₁ := small_cap hd hd' (sub_nonneg.mpr (JS.mix_lb hn ha hb hv hw hm)) h
  have h₂ := clipped n (mid_one hn ha hb hv hw hm)
  rw [rad_pow _ hn] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (le_min ht.1 (sub_nonneg.mpr ht.2))
  have h₅ := mul_le_mul_of_nonneg_left (root_all hn ha hb hv hw ht) (coeff_pos n C).le
  refine h₄.trans (le_trans (le_of_eq ?_) h₅)
  unfold coeff
  ring

end Planar.LW
