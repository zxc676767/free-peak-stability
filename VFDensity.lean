import VBase
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V.Flat
open BP Ref
variable {n k : ℕ} {s c m x y d ε a b : ℝ}

theorem p_formula (n : ℕ) (s x : ℝ) :
    ref n s x = Real.exp (-x) * T s x ^ n / moment n (T s) 0 := by
  simp [ref,flat,show high s 0 = T s by ext;simp [high]]

theorem p_cont (n : ℕ) (s : ℝ) : Continuous (ref n s) := by
  simp_rw [show ref n s = _ from funext (p_formula n s)]
  exact (((Real.continuous_exp.comp continuous_id'.neg).mul ((T_continuous s).pow n))).div_const _

theorem high_int (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) (hk : k ≤ 2) :
    IntegrableOn (fun x => flat n s c x*x^k) (Ioi 0) := by
  apply ((moment_int (high_arc s hc) hs hk).integrable.div_const (moment n (high s c) 0)).congr
  filter_upwards with t
  rw [flat,div_mul_eq_mul_div]

theorem high_raw (n k : ℕ) (s c : ℝ) :
    (∫ x in Ioi (0:ℝ), flat n s c x*x^k) =
      moment n (high s c) k / moment n (high s c) 0 := by
  unfold flat
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  rfl

theorem density_stats (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    IntegrableOn (flat n s c) (Ioi 0) ∧
    IntegrableOn (fun t => flat n s c t*t) (Ioi 0) ∧
    IntegrableOn (fun t => flat n s c t*t^2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), flat n s c t) = 1 ∧
    (∫ t in Ioi (0:ℝ), flat n s c t*t) = avg n (high s c)+1 ∧
    (∫ t in Ioi (0:ℝ), flat n s c t*t^2) =
      BP.var n (high s c)+1+(avg n (high s c)+1)^2 := by
  refine ⟨by simpa using high_int hs hc (by decide : 0 ≤ 2),
    by simpa using high_int hs hc (by decide : 1 ≤ 2),high_int hs hc le_rfl,?_,?_,?_⟩
  · simpa only [pow_zero,mul_one,div_self (mass_pos (high_arc s hc) hs).ne']
      using high_raw n 0 s c
  · simpa only [pow_one,avg,sub_add_cancel] using high_raw n 1 s c
  rw [high_raw,BP.var];ring

theorem ref_stats (hs : 0 < 1+(n:ℝ)*s) :
    IntegrableOn (ref n s) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), ref n s t) = 1 ∧
    (∫ t in Ioi (0:ℝ), ref n s t*t) = Center.mu n s+1 ∧
    (∫ t in Ioi (0:ℝ), ref n s t*t^2) =
      sigma2 n s+1+(Center.mu n s+1)^2 := by
  obtain ⟨hi,_,_,hi'⟩ := density_stats hs le_rfl
  rw [show high s 0 = T s by ext;simp [high],ref_avg hs,ref_var hs] at hi'
  exact ⟨hi,hi'⟩

end Planar.V.Flat
