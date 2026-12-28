import TFCross
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Above a genuine truncation, the positive root of a positive
constant plus a positive multiple of t^n is strictly midpoint convex
if n>1. A weighted Jensen argument avoids endpoint derivatives. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

variable {A B u v : ℝ}

theorem norm_pair (hn : 1 < n) (ha : 0 < A) (hb : 0 < B) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (huv : u < v)
    (he : u^n = A*x^n+B) (hf : v^n = A*y^n+B) :
    A*((x+y)/2)^n+B < ((u+v)/2)^n := by
  let c := u/(u+v)
  let d := v/(u+v)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have hs : c+d = 1 := by rw [show c+d = _ from (add_div u v (u+v)).symm,div_self (by positivity)]
  have hpow : StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x^n) := by
    simpa only [Real.rpow_natCast] using strictConvexOn_rpow (show (1:ℝ)<n by exact_mod_cast hn)
  have h₁ := hpow.convexOn.2 (show x/u ∈ Ici (0:ℝ) by exact (div_pos hx hu).le)
    (show y/v ∈ Ici (0:ℝ) by exact (div_pos hy hv).le) hc.le hd.le hs
  have h₂ := hpow.2 (show 1/u ∈ Ici (0:ℝ) by exact (one_div_pos.mpr hu).le)
    (show 1/v ∈ Ici (0:ℝ) by exact (one_div_pos.mpr hv).le)
    (one_div_lt_one_div_of_lt hu huv).ne' hc hd hs
  have h₃ : c*(x/u)+d*(y/v) = (x+y)/(u+v) := by unfold c d; field_simp; ring
  have h₄ : c*(1/u)+d*(1/v) = 2/(u+v) := by unfold c d; field_simp; ring
  simp only [smul_eq_mul,h₃,h₄,div_pow,one_pow] at h₁ h₂
  have h₅ (a b : ℝ) (h : a^n=A*b^n+B) (hp : 0 < a) :
      A*(b^n/a^n) + B*(1/a^n) = 1 := by field_simp; linarith only [h]
  have h₆ : A*((x+y)^n/(u+v)^n)+B*(2^n/(u+v)^n) < 1 := by
    apply (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
      (mul_lt_mul_of_pos_left h₂ hb)).trans_eq
    linear_combination c*(h₅ u x he hu) + d*(h₅ v y hf hv) + hs
  rw [div_pow,div_pow]
  field_simp at h₆ ⊢
  rw [div_lt_iff₀ (by positivity),one_mul] at h₆
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr h₆

theorem no_mixed_tail (hd : Dom I) (hr : Adm I R) (hn : 1 < n)
    (ha : a ∈ insert 0 I) (hp : 0 < A) (hq : 0 < B)
    (he : ∀ t ∈ I, a ≤ t → R t ^ n = A*t^n+B) : False := by
  obtain ⟨x,hx,hax⟩ : ∃ x ∈ I, a < x := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · obtain ⟨x,hx⟩ := hd.nonempty
      exact ⟨x,hx,hd.pos x hx⟩
    exact hd.lt ha
  obtain ⟨y,hy,hxy⟩ := hd.lt hx
  have hx' := hd.pos x hx
  have hy' := hd.pos y hy
  have hu : 0 < R x := lt_of_le_of_ne (hr.nn x hx) (by
    intro h
    have hv := he x hx hax.le
    rw [← h,zero_pow (by omega : n ≠ 0)] at hv
    exact (show 0 < A*x^n+B by positivity).ne hv)
  have hl : R x < R y := by
    rw [← pow_lt_pow_iff_left₀ (hr.nn x hx) (hr.nn y hy) (by omega : n ≠ 0),he x hx hax.le,
      he y hy (hax.trans hxy).le]
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxy hx'.le (by omega : n ≠ 0)) hp) _
  have he' := norm_pair hn hp hq hx' hy' hu (hu.trans hl) hl (he x hx hax.le)
    (he y hy (hax.trans hxy).le)
  have hm : (x+y)/2 ∈ I := hd.lower hy (by positivity) (by linarith)
  have hc := hr.conc.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1:ℝ)/2*x + 1/2*y = (x+y)/2 by ring] at hc
  have hh : (R x+R y)/2 ≤ R ((x+y)/2) := by linarith only [hc]
  have hh' := pow_le_pow_left₀ (by have := hu.trans hl; positivity) hh n
  rw [he _ hm (by linarith)] at hh'
  exact (not_lt.mpr hh') he'

end Planar.TF
