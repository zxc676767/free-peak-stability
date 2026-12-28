import JGIntegrable
import JGVariance

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem F_zero (ha : 0 ≤ a) : JH.F 0 a = 1 := by
  simp [JH.F,S,ha]

theorem info_end (hn : 0 < n) :
    ∀ᵐ x ∂law (le_refl n), info (dens n n) x = S n x + Real.log (JH.F n n) := by
  filter_upwards [info_formula hn le_rfl,law_support hn le_rfl] with x hx h
  rw [hx,tail,Nat.sub_self,F_zero (sub_nonneg.mpr h.2),Real.log_one,sub_zero]

theorem end_centered (hn : 0 < n) :
    QP.centered (law (le_refl n)) (dens n n) =ᵐ[law (le_refl n)] JH.centered n := by
  letI := law_prob hn le_rfl
  have h : entropy (law (le_refl n)) (dens n n) = ((n:ℝ)-d n) + Real.log (JH.F n n) := by
    rw [entropy,integral_congr_ae (info_end hn),integral_add (sum_int hn le_rfl) (integrable_const _),
      integral_const,measureReal_univ_eq_one,one_smul,law_self,JH.mean hn]
  filter_upwards [info_end hn] with x hx
  rw [QP.centered,JH.centered,h,hx]
  ring

theorem var_end (hn : 0 < n) : var (le_refl n) = (n:ℝ)*(1-JH.δ n) := by
  rw [var,QP.variance,integral_congr_ae ((end_centered hn).pow_const 2),law_self,
    (JH.centered_sq hn).2,δ]
  field_simp

end Planar.JG
