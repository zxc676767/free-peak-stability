import VCRoot

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.V.Cmp
open BP Ref ND Dimension CX BL
variable {n : ℕ} {s c m x y t z a b d u v r K : ℝ} {f g : Space n → ℝ}
  {D F G P Q : ℝ → ℝ}


def Bends (s : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 < x → x < y → y < z →
    (T s z - T s y)*D x + (T s y - T s x)*D z ≤ (T s z - T s x)*D y

theorem bends (h : Arc s F) (u c : ℝ) : Bends s (fun x => F x-u*BP.high s c x) := by
  intro x y z hx hxy hyz
  have ha := sub_pos.mpr (T_strict s hyz)
  have hb := sub_pos.mpr (T_strict s hxy)
  have hd := add_pos ha hb
  have he : (T s z-T s y)/((T s z-T s y)+(T s y-T s x)) +
      (T s y-T s x)/((T s z-T s y)+(T s y-T s x)) = 1 := by rw [← add_div,div_self hd.ne']
  have hc := h.chord x z y _ _ hx (hx.trans (hxy.trans hyz)) (hx.trans hxy)
    (div_pos ha hd).le (div_pos hb hd).le he (by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']; ring)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hd] at hc
  simp only [BP.high]
  linarith only [hc]

def spread (s : ℝ) :=
  1 + 2*T s 3/(T s 3-T s 2) + 2/(T s 2-T s 1)

theorem spread_ge (s : ℝ) : 1 ≤ spread s := by
  have hp := T_pos s (by norm_num : (0:ℝ) < 3)
  have ha := sub_pos.mpr (T_strict s (by norm_num : (2:ℝ) < 3))
  have hb := sub_pos.mpr (T_strict s (by norm_num : (1:ℝ) < 2))
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*T s 3/(T s 3-T s 2))).trans
    (le_add_of_nonneg_right (by positivity))

theorem extrapolate (h : Bends s D) (hd : 0 ≤ d)
    (h₁ : |D 1| ≤ d) (h₂ : |D 2| ≤ d) (h₃ : |D 3| ≤ d) (hx : 0 < x) :
    D x ≤ spread s * d * (1+T s x) := by
  have hp := T_pos s (by norm_num : (0:ℝ) < 3)
  have hp' := T_pos s (by norm_num : (0:ℝ) < 1)
  have hx' := T_pos s hx
  have ha := sub_pos.mpr (T_strict s (by norm_num : (2:ℝ) < 3))
  have hb := sub_pos.mpr (T_strict s (by norm_num : (1:ℝ) < 2))
  have hu := (le_abs_self _).trans h₂
  have hl := (neg_le_abs _).trans h₃
  have hr := (neg_le_abs _).trans h₁
  rcases lt_trichotomy x 2 with e|e|e
  · have he := h x 2 3 hx e (by norm_num)
    have hz := sub_pos.mpr (T_strict s e)
    refine le_trans (b:=2*T s 3/(T s 3-T s 2)*d) ?_ ?_
    · rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      nlinarith only [he,mul_le_mul_of_nonneg_left hu (add_pos ha hz).le,
        mul_le_mul_of_nonneg_left hl hz.le,mul_nonneg hd hx'.le,mul_nonneg hd ha.le]
    · have hle : 2*T s 3/(T s 3-T s 2) ≤ spread s :=
        (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
      exact (mul_le_mul_of_nonneg_right hle hd).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (spread_ge s)) hd)
          (le_add_of_nonneg_right hx'.le))
  · subst x
    exact hu.trans ((le_mul_of_one_le_left hd (spread_ge s)).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans (spread_ge s)) hd)
        (le_add_of_nonneg_right hx'.le)))
  have he := h 1 2 x one_pos (by norm_num) e
  have hz := sub_pos.mpr (T_strict s e)
  refine le_trans (b:=2/(T s 2-T s 1)*d*T s x) ?_ ?_
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hb]
    nlinarith only [he,mul_le_mul_of_nonneg_left hu (add_pos hz hb).le,
      mul_le_mul_of_nonneg_left hr hz.le,mul_nonneg hd hp'.le,mul_nonneg hd hb.le]
  have hle : 2/(T s 2-T s 1) ≤ spread s :=
    le_add_of_nonneg_left (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hle hd) (le_add_of_nonneg_left zero_le_one)
    hx'.le (mul_nonneg (zero_le_one.trans (spread_ge s)) hd)

end Planar.V.Cmp
