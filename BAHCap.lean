import NAResult
import FLIntegral
import VFreeLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

def rate (s : ℝ) (F : ℕ → Space n → ℝ) (j : ℕ) := Real.sqrt (V.errorV s (F j))

def Fit (s : ℝ) (f g : Space n → ℝ) (t : ℝ) :=
  Law s g ∧ BL.mean g = Center.mu n s ∧ M g = M f * Real.exp t

def price (s u v : ℝ) (f g : Space n → ℝ) :=
  priceGap s u v (M f) (level f u) (level f v) g

theorem rate_limit (hf : Tendsto F atTop (near n s)) :
    Tendsto (rate s F) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using ((error_limit n s).comp hf).sqrt

theorem rate_pos (hf : Tendsto F atTop (near n s)) :
    ∀ᶠ j in atTop, 0<rate s F j :=
  (hf.eventually (near_data n s)).mono fun _ h => Real.sqrt_pos.mpr h.2

theorem cap_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hg : Fit s f g t) :
    (∫ y in Iic (0:ℝ), price s u v f g y) = V.Flat.small n s 0 t := by
  have he (y : ℝ) : M f*Real.exp (-y)=M g*Real.exp (-(t+y)) := by
    rw [hg.2.2,mul_assoc,← Real.exp_add,show t+ -(t+y)= -y by ring]
  have hem (y : ℝ) (hy : y< -t) : HI.slice g (M f) y=∅ := by
    refine Set.eq_empty_iff_forall_not_mem.mpr ?_
    intro x hx
    rw [HI.slice,mem_setOf_eq,he] at hx
    have hh : 1 < Real.exp (-(t+y)) := Real.one_lt_exp_iff.mpr (by linarith only [hy])
    exact (not_le.mpr (lt_mul_of_one_lt_right hg.1.M_eq.1 hh)) (hx.trans (hg.1.M_eq.2 x))
  have h : (∫ y in Iic (0:ℝ), price s u v f g y) = ∫ y in Ioc (-t) 0, V.ref n s (t+y) := by
    rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y : ℝ, y ≠ -t from by rw [ae_iff]; simp] with y hy
    by_cases hy' : y ≤ 0
    · rw [indicator_of_mem (show y∈Iic (0:ℝ) from hy')]
      unfold price priceGap
      rw [family,if_neg (not_lt.mpr hy')]
      rcases lt_or_gt_of_ne hy with ht | ht
      · rw [indicator_of_not_mem (show y∉Ioc (-t) 0 from fun h => (not_le_of_gt ht) h.1.le),
          hem y ht]
        simp [HG.delta]
      rw [indicator_of_mem (show y∈Ioc (-t) 0 from ⟨ht,hy'⟩)]
      have hl : HI.slice g (M f) y = level g (t+y) := by
        unfold HI.slice level
        rw [he]
      rw [hl,he,← FL.level_mass hg.1 hn hs hg.2.1 (by linarith only [ht] : 0<t+y)]
      simp [HG.delta,mul_comm]
    rw [indicator_of_not_mem (show y∉Iic (0:ℝ) from hy'),
      indicator_of_not_mem (show y∉Ioc (-t) 0 from fun h => hy' h.2)]
  rw [h,V.Flat.small]
  simp only [pow_zero,mul_one]
  change _ = ∫ y in Ioc (0:ℝ) t, V.ref n s y
  rcases le_total 0 t with ht | ht
  · rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr ht),
      intervalIntegral.integral_comp_add_left,add_neg_cancel,add_zero,
      intervalIntegral.integral_of_le ht]
  rw [Ioc_eq_empty_of_le (neg_nonneg.mpr ht),Ioc_eq_empty_of_le ht,
    setIntegral_empty,setIntegral_empty]

end Planar.BAH