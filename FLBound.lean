import FLSupport

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FL
open BP Ref ND Dimension V V.Free
variable {n : ℕ} {s c d R a b t : ℝ} {f g h : Space n → ℝ}

def correction (n : ℕ) (s c : ℝ) := 2 * factor n s * ref n s (BP.time (-s) c)

theorem distance_bounds (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hc : c ∈ BP.interval (-s)) (ha : Approx s c f g)
    (hsmall : factor n s * lost n s c ≤ 1/2) :
    lost n s c * (1 - correction n s c) ≤ FP.dist s f ∧ FP.dist s f ≤ lost n s c := by
  refine ⟨FP.lower ha.src hn hs ?_, (FP.upper ha.law ha.mean).trans (ha.bounds hn hs hc).2⟩
  intro h hh he
  have hp := ref_pos hs (MT.time_pos hc)
  rcases le_total (BL.tv f h) (lost n s c) with hl|hl
  · have h₁ := support hh hn hs he (MT.time_pos hc) ha.src.M_eq.1.le
    have h₂ := pressure_tv hh ha.src ha.src.M_eq.1.le
    rw [pressure_peak ha.src,sub_zero,tv_symm] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (peak_lower hn hs hc ha hh he hl hsmall) hp.le
    change lost n s c + _ ≤ _ at h₁
    unfold correction
    linarith only [h₁,h₂,h₃]
  have hr : 0 ≤ correction n s c :=
    mul_nonneg (mul_nonneg (by norm_num) (factor_pos hs).le) hp.le
  exact (mul_le_of_le_one_right (Flat.small_nonneg hs _) (sub_le_self _ hr)).trans hl

theorem correction_zero (hn : 0 < n) (s : ℝ) :
    Tendsto (correction n s) (𝓝[>] 0) (𝓝 0) := by
  have hh := ((Flat.p_cont n s).continuousAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mp (Flat.delta_zero s)).1).const_mul (2*factor n s)
  simpa only [Flat.p_formula,T_zero,zero_pow hn.ne',mul_zero,zero_div] using hh

theorem is_small (n : ℕ) (s : ℝ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), factor n s * lost n s c ≤ 1/2 := by
  have ht := ((Flat.small0 n s).comp (Flat.delta_zero s)).const_mul (factor n s)
  rw [mul_zero] at ht
  exact (ht.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))).mono fun _ h => le_of_lt h

end Planar.FL

