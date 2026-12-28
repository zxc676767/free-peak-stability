import FLCross
import FLMod

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

theorem excess_bound (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean g = Center.mu n s) (hd : 0 < d)
    (hm : M f ≤ M g*Real.exp (-d)) : Flat.small n s 0 d ≤ BL.tv f g := by
  have hu := pressure_tv hg hf hf.M_eq.1.le
  rw [pressure_peak hf,sub_zero,tv_symm] at hu
  rw [← pressure_eq hg hn hs he hd]
  exact (monotone_pressure hg hf.M_eq.1.le hm).trans hu

theorem deficit_bound (hf : Law s f) (hg : Law s g) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : BL.mean g = Center.mu n s) (hd : 0 < d)
    (hm : M g*Real.exp (-d) ≤ M f) : TD.dist s f - peak n s*d ≤ BL.tv f g := by
  obtain ⟨t,ht,hc⟩ := pressure_cross hf hn hs
  have h₁ := pressure_tv hf hg (mul_pos hf.M_eq.1 (Real.exp_pos (-t))).le
  have hm' : M g * Real.exp (-(d+t)) ≤ M f * Real.exp (-t) := by
    rw [neg_add,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  have h₂ := monotone_pressure hg (mul_pos hg.M_eq.1 (Real.exp_pos _)).le hm'
  rw [pressure_eq hg hn hs he (add_pos hd ht)] at h₂
  linarith only [h₁,h₂,hc,cdf_lip hn hs ht hd]

/-- A uniform quantitative lower bound using only the same-peak distance. -/
theorem free_lower (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hd : 0 < d) :
    min (Flat.small n s 0 d) (TD.dist s f - peak n s*d) ≤ FP.dist s f := by
  apply FP.lower hf hn hs
  intro g hg he
  rcases le_total (M f) (M g*Real.exp (-d)) with h|h
  · exact min_le_of_left_le (excess_bound hf hg hn hs he hd h)
  exact min_le_of_right_le (deficit_bound hf hg hn hs he hd h)

theorem zero_iff (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    FP.dist s f = 0 ↔ TD.dist s f = 0 := by
  have hr := FP.bounds hf hn hs
  refine ⟨fun he => le_antisymm ?_ (hr.1.trans hr.2),fun ht =>
    le_antisymm (hr.2.trans_eq ht) hr.1⟩
  by_contra! hp
  have ha := peak_pos hn hs
  let d := TD.dist s f / (2*peak n s)
  have hd : 0 < d := div_pos hp (by positivity)
  have heq : peak n s*d = TD.dist s f/2 := by
    unfold d
    field_simp
    ring
  have hx : 0 < TD.dist s f - peak n s*d := by rw [heq];linarith only [hp]
  exact (not_le.mpr (lt_min (small_pos hs hd) hx)) ((free_lower hf hn hs hd).trans_eq he)

theorem zero_iff_gauge (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    FP.dist s f = 0 ↔
      ∃ z K, PR.Solid K ∧ 0 ∈ K ∧ M f * volume.real K * moment n (T s) 0 = 1 ∧
        f = TD.gauge s (M f) K z := by
  rw [zero_iff hf hn hs,TD.zero_iff hf hn hs,BL.mean,← (hf.var_sharp hn hs).2]
  exact (exact_gauge hf hn hs).2

end Planar.FL

