import JHTune
import JHTailDensity
import JHInfo
import JHMeanBound

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem below_std (hn : 0 < n) (ha : 0 < cut n t)
    (hb : 0 < b) (he : wn n t = b) :
    ∀ᵐ x ∂below n t, std (below n t) (pdf n t) x =
      (U n x - ∫ z, U n z ∂below n t)/Real.sqrt b := by
  letI := below_prob hn ha
  filter_upwards [below_centered hn ha] with x hx
  rw [std,hx,below_variance hn ha,he,Real.sqrt_mul hb.le,U]
  unfold U
  rw [integral_div,integral_sub (below_sum_int hn ha) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul]
  rw [← sub_div,div_div,mul_comm (Real.sqrt b)]
  congr 1
  ring

def B (l r b : ℝ) := (r + 2/QC.Phi l)/Real.sqrt b

theorem below_cdf (hn : 0 < n) (ha : 0 < cut n t) (hb : 0 < b) (he : wn n t = b)
    {l r : ℝ} (hf : QC.Phi l/2 ≤ F n (cut n t)) (ht : t ≤ r) :
    (∀ᵐ x ∂below n t, std (below n t) (pdf n t) x ≤ B l r b) ∧
    (stdLaw (below n t) (pdf n t)).real (Iic (B l r b)) = 1 := by
  letI := below_prob hn ha
  have hs : ∀ᵐ x ∂below n t, std (below n t) (pdf n t) x ≤ B l r b := by
    filter_upwards [below_std hn ha hb he,below_bound hn ha hf ht] with x hx hx'
    rw [hx]
    exact div_le_div_of_nonneg_right hx' (Real.sqrt_nonneg _)
  refine ⟨hs,?_⟩
  rw [stdLaw,map_measureReal_apply (below_spec hn ha).std_meas measurableSet_Iic]
  have hh : std (below n t) (pdf n t) ⁻¹' Iic (B l r b) =ᵐ[below n t] univ := by
    filter_upwards [hs] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => hx⟩
  rw [Measure.real,measure_congr hh,measure_univ,ENNReal.toReal_one]

/-- The simplex-truncated product proof of the finite-dimensional counterexample. -/
theorem finite_example (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ l r, l < r ∧ w l < b ∧ b < w r ∧ 0 < 1-QC.Phi (B l r b) ∧
    ∀ᶠ n in atTop, ∃ t ∈ Icc l r, 0 < cut n t ∧ QC.Phi l/2 ≤ F n (cut n t) ∧
      IsProbabilityMeasure (below n t) ∧ Density (below n t) (pdf n t) ∧
      variance (below n t) (pdf n t) = b*n ∧
      (∀ᵐ x ∂below n t, std (below n t) (pdf n t) x ≤ B l r b) ∧
      (stdLaw (below n t) (pdf n t)).real (Iic (B l r b)) = 1 := by
  obtain ⟨l,r,hlr,hl,hr,ht⟩ := tune hb
  refine ⟨l,r,hlr,hl,hr,sub_pos.mpr (QC.Phi_lt _),?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨hn,t,ht,ha,hf,he⟩ := hn
  exact ⟨t,ht,ha,hf,below_prob hn ha,below_spec hn ha,by rw [below_variance hn ha,he],
    below_cdf hn ha hb.1 he hf ht.2⟩

end Planar.JH
