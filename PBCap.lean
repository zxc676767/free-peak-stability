import ODResult
import FLIntegral
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PB
open Dimension ND Ref JS NA OD
variable {s u v a : ℝ} {F G : ℕ → Space 2 → ℝ} {P : ℕ → Space 2}
  {D : ℕ → Set (Space 2)} {l d : ℕ → ℝ} {j : ℕ} {g : Space 2 → ℝ}

/-- Any fitted law contributes exactly the reference cap at heights above
the input peak. The value at the moving cutoff is irrelevant. -/
theorem cap_eq (hs : 0<1+((2:ℕ):ℝ)*s)
    (hg : Matches s u v F P D l d a j g) :
    (∫ y in Iic (0:ℝ), priceGap s u v (M (F j)) (level (F j) u) (level (F j) v) g y) =
      V.Flat.small 2 s 0 (clockShift s u v F a j) := by
  let τ := clockShift s u v F a j
  let p := priceGap s u v (M (F j)) (level (F j) u) (level (F j) v) g
  have h : (∫ y in Iic (0:ℝ), p y) = ∫ y in Ioc (-τ) 0, V.ref 2 s (τ+y) := by
    rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ -τ from by rw [ae_iff]; simp] with y hy
    by_cases hy' : y ≤ 0
    · rw [indicator_of_mem (show y∈Iic (0:ℝ) from hy')]
      unfold p priceGap
      rw [family,if_neg (not_lt.mpr hy')]
      rcases lt_or_gt_of_ne hy with ht | ht
      · rw [indicator_of_not_mem (show y∉Ioc (-τ) 0 from fun h => (not_le_of_gt ht) h.1.le),
          hg.2.2.2.2 y ht]
        simp [HG.delta]
      rw [indicator_of_mem (show y∈Ioc (-τ) 0 from ⟨ht,hy'⟩)]
      have he : M (F j)*Real.exp (-y)=M g*Real.exp (-(τ+y)) := by
        rw [hg.2.2.1,mul_assoc,← Real.exp_add,show clockShift s u v F a j+ -(τ+y)= -y by
          unfold τ; ring]
      have hl : HI.slice g (M (F j)) y = level g (τ+y) := by
        unfold HI.slice level
        rw [he]
      rw [hl,he,← FL.level_mass hg.1 (by decide) hs hg.2.1 (by linarith only [ht] : 0<τ+y)]
      simp [HG.delta,mul_comm]
    rw [indicator_of_not_mem (show y∉Iic (0:ℝ) from hy'),
      indicator_of_not_mem (show y∉Ioc (-τ) 0 from fun h => hy' h.2)]
  rw [h,V.Flat.small]
  simp only [pow_zero,mul_one]
  change _ = ∫ y in Ioc (0:ℝ) τ, V.ref 2 s y
  rcases le_total 0 τ with ht | ht
  · rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr ht),
      intervalIntegral.integral_comp_add_left,add_neg_cancel,add_zero,
      intervalIntegral.integral_of_le ht]
  rw [Ioc_eq_empty_of_le (neg_nonneg.mpr ht),Ioc_eq_empty_of_le ht,
    setIntegral_empty,setIntegral_empty]

end Planar.PB
