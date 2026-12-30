import Z8EMills
import Z8BBracket
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}


open QC TG Z8B

def p10 (x : ℝ) := 1-x^2/2+x^4/8-x^6/48+x^8/384-x^10/3840
def p12 (x : ℝ) := p10 x+x^12/46080
def i13 (x : ℝ) := upperPoly x-x^11/42240+x^13/599040

theorem low10 (ha : 0 ≤ a) : p10 a ≤ TG.G a := by
  have hd (u : ℝ) : HasDerivAt (fun t => TG.G t-p10 t)
      (u*((1-u^2/2+u^4/8-u^6/48+u^8/384)-TG.G u)) u := by
    have h := hasDerivAt_id' u
    convert (G_deriv u).sub (((((((h.pow 2).div_const 2).const_sub 1).add
      ((h.pow 4).div_const 8)).sub ((h.pow 6).div_const 48)).add
      ((h.pow 8).div_const 384)).sub ((h.pow 10).div_const 3840)) using 1
    norm_num
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt ha (fun u _ => hd u)
  rw [G_zero,show p10 0 = 1 by norm_num [p10]] at he
  linarith only [he,mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (G_octic hu.1))) ha]

theorem high12 (ha : 0 ≤ a) : TG.G a ≤ p12 a := by
  have hd (u : ℝ) : HasDerivAt (fun t => p12 t-TG.G t)
      (u*(TG.G u-p10 u)) u := by
    have h := hasDerivAt_id' u
    convert (((((((((h.pow 2).div_const 2).const_sub 1).add
      ((h.pow 4).div_const 8)).sub ((h.pow 6).div_const 48)).add
      ((h.pow 8).div_const 384)).sub ((h.pow 10).div_const 3840)).add
      ((h.pow 12).div_const 46080)).sub (G_deriv u)) using 1
    norm_num [p10]
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt ha (fun u _ => hd u)
  rw [G_zero,show p12 0 = 1 by norm_num [p10,p12]] at he
  linarith only [he,mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (low10 hu.1))) ha]

theorem high13 (ha : 0 ≤ a) : H a ≤ TG.K/2 + i13 a := by
  have hd (u : ℝ) : HasDerivAt (fun t => i13 t - H t) (p12 u-TG.G u) u := by
    have h := hasDerivAt_id' u
    convert (((((((h.sub ((h.pow 3).div_const 6)).add
      ((h.pow 5).div_const 40)).sub ((h.pow 7).div_const 336)).add
      ((h.pow 9).div_const 3456)).sub ((h.pow 11).div_const 42240)).add
      ((h.pow 13).div_const 599040)).sub (H_deriv u)) using 1
    norm_num [p10,p12]
    ring
  obtain ⟨u,hu,he⟩ := TZ.mvt ha (fun u _ => hd u)
  rw [H_zero,show i13 0 = 0 by norm_num [i13,upperPoly,approx]] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr (high12 hu.1)) ha]

def second (x : ℝ) := (1+x^2)*mills x-x

theorem second_check : 0.2 ≤ second 1.35 := by
  rw [second,le_sub_iff_add_le,mills_alt,←mul_div_assoc,le_div_iff₀ (TG.G_pos _)]
  have hg := high12 (by norm_num : (0:ℝ) ≤ 1.35)
  have hh := high13 (by norm_num : (0:ℝ) ≤ 1.35)
  unfold p12 p10 at hg
  unfold i13 upperPoly approx at hh
  linarith only [pi_bracket.1,hg,hh]

theorem half_tail : 0.308 ≤ 1-Phi (1/2) := by
  rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,Phi,div_le_iff₀ TG.K_pos]
  have hh := Z8B.H_upper (by norm_num : (0:ℝ) ≤ 1/2)
  unfold upperPoly approx at hh
  linarith only [pi_bracket.1,hh]

theorem one_tail : 0.158 ≤ 1-Phi 1 := by
  rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,Phi,div_le_iff₀ TG.K_pos]
  have hh := Z8B.H_upper (by norm_num : (0:ℝ) ≤ 1)
  unfold upperPoly approx at hh
  linarith only [pi_bracket.1,hh]

theorem one_cdf : 0.84 ≤ Phi 1 := by
  rw [Phi,le_div_iff₀ TG.K_pos]
  have hh := H_lower (by norm_num : (0:ℝ) ≤ 1)
  unfold approx at hh
  linarith only [pi_bracket.2,hh]

end Planar.Z8E