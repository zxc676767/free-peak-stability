import VFShift
import TPCrossing

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem p_pos (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) : 0 < ref n s y := by
  rw [p_formula]
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos (T_pos s hy) _)) (mass_pos (T_arc s) hs)

theorem relative (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) :
    ref n s x * flat n s c y ≤ flat n s c x * ref n s y := by
  have ha := T_pos s hx
  have hb := T_pos s (hx.trans_le hxy)
  have hh : T s x * (T s y+c) ≤ (T s x+c) * T s y := by
    nlinarith only [mul_le_mul_of_nonneg_right ((T_strict s).monotone hxy) hc]
  have h1 := mass_pos (T_arc s) hs
  have h2 := mass_pos (high_arc s hc) hs
  rw [p_formula,p_formula,flat,flat,high,high]
  apply le_trans (b:=Real.exp (-x) * Real.exp (-y) /
      (moment n (T s) 0 * moment n (high s c) 0) * (T s x * (T s y+c))^n)
  · rw [mul_pow]
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n)
    (by positivity : 0 ≤ Real.exp (-x) * Real.exp (-y) /
      (moment n (T s) 0 * moment n (high s c) 0))).trans_eq ?_
  rw [mul_pow]
  ring

theorem crossing (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    ∃ a > 0, (∀ t ∈ Ioc 0 a, ref n s t ≤ flat n s c t) ∧
      (∀ t ∈ Ioi a, flat n s c t ≤ ref n s t) := by
  obtain ⟨hi,_,_,hm,_⟩ := density_stats hs hc
  obtain ⟨hj,hm',_⟩ := ref_stats hs
  have he := hm.trans hm'.symm
  obtain ⟨x,hx,he₁⟩ := TD.somewhere_le hi hj he
  obtain ⟨y,hy,he₂⟩ := TD.somewhere_le hj hi he.symm
  have hh : Continuous (flat n s c) :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (((T_continuous s).add continuous_const).pow n)).div_const _
  obtain ⟨a,ha,h⟩ := isPreconnected_Ioi.intermediate_value
    (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from hy)
    (hh.sub (p_cont n s)).continuousOn
    (show (0:ℝ) ∈ Icc ((flat n s c-ref n s) x) ((flat n s c-ref n s) y)
      from ⟨sub_nonpos.mpr he₁,sub_nonneg.mpr he₂⟩)
  have eq : flat n s c a = ref n s a := sub_eq_zero.mp h
  refine ⟨a,ha,?_,?_⟩
  · intro t ht
    have e := relative hs hc ht.1 ht.2
    rw [eq] at e
    exact le_of_mul_le_mul_right e (p_pos hs ha)
  intro t ht
  have e := relative hs hc ha (le_of_lt ht)
  rw [eq] at e
  exact le_of_mul_le_mul_left e (p_pos hs ha)

end Planar.V.Flat
