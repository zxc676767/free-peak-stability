import Z9TBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1

variable {X W : ℝ → ℝ}


structure Rank (X : ℝ → ℝ) : Prop where
  mono : MonotoneOn X I
  int : Integrable X unitM
  zero : (∫ u, X u ∂unitM) = 0

def tail (X : ℝ → ℝ) (p : ℝ) := ∫ u in Ioi p, X u ∂unitM

theorem low_mass (hp : p ∈ I) : unitM.real (Iic p) = p := by
  have he : Iic p ∩ I = Ioc 0 p := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hp.2⟩⟩
  rw [unitM,measureReal_restrict_apply measurableSet_Iic,he,Measure.real,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hp.1.le]

theorem high_mass (hp : p ∈ I) : unitM.real (Ioi p) = 1-p := by
  rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,low_mass hp]

theorem split (hi : Integrable X unitM) (p : ℝ) :
    (∫ u in Iic p, X u ∂unitM)+tail X p = ∫ u, X u ∂unitM := by
  simpa only [compl_Iic,tail] using integral_add_compl (measurableSet_Iic (a:=p)) hi

theorem Rank.low (h : Rank X) (p : ℝ) :
    (∫ u in Iic p, X u ∂unitM) = -tail X p :=
  eq_neg_of_add_eq_zero_left ((split h.int p).trans h.zero)

theorem Rank.bounds (h : Rank X) (hp : p ∈ I) :
    -tail X p ≤ p*X p ∧ (1-p)*X p ≤ tail X p := by
  have hu : ∀ᵐ u ∂unitM, u ∈ I := ae_restrict_mem measurableSet_Ioo
  have hl := integral_mono_ae (h.int.integrableOn (s:=Iic p)) (integrable_const (X p)) (by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Iic] with u h₁ h₂
    exact h.mono h₁ hp h₂)
  have hr := integral_mono_ae (integrable_const (X p)) (h.int.integrableOn (s:=Ioi p)) (by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Ioi] with u h₁ h₂
    exact h.mono hp h₁ (le_of_lt h₂))
  rw [h.low,setIntegral_const,low_mass hp,smul_eq_mul] at hl
  rw [setIntegral_const,high_mass hp,smul_eq_mul] at hr
  exact ⟨hl,hr⟩

theorem Rank.nn (h : Rank X) (hp : p ∈ I) : 0 ≤ tail X p := by
  obtain ⟨hl,hr⟩ := h.bounds hp
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2.le),
    mul_le_mul_of_nonneg_left hr hp.1.le]

theorem Rank.support (h : Rank X) (hp : p ∈ I) (hq : q ∈ I) :
    tail X q ≤ tail X p+(p-q)*X p := by
  have hi : Integrable (fun u => X u-X p) unitM := h.int.sub (integrable_const _)
  have hs := integral_mono_ae (hi.indicator (measurableSet_Ioi (a:=q)))
    (hi.indicator (measurableSet_Ioi (a:=p))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases he : p < u
      · have H := h.mono hp hu he.le
        simp only [indicator,mem_Ioi,if_pos he]
        split <;> linarith
      have H := h.mono hu hp (le_of_not_gt he)
      simp only [indicator,mem_Ioi,if_neg he]
      split <;> linarith)
  rw [integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    integral_sub h.int.integrableOn (integrable_const _),setIntegral_const,high_mass hq,
    integral_sub h.int.integrableOn (integrable_const _),setIntegral_const,high_mass hp,
    smul_eq_mul,smul_eq_mul] at hs
  unfold tail
  linarith only [hs]

theorem Rank.concave (h : Rank X) (hp : p ∈ I) :
    2*tail X (1/2)*min p (1-p) ≤ tail X p := by
  have hc := h.support hp (by constructor <;> norm_num : 1/2 ∈ I)
  obtain ⟨hl,hr⟩ := h.bounds hp
  rcases le_total p (1-p) with he|he
  · rw [min_eq_left he]
    linarith only [mul_le_mul_of_nonneg_left hc hp.1.le,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)]
  rw [min_eq_right he]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp.2.le),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr he)]

theorem Rank.positive (h : Rank X) (hp : p ∈ I)
    (hv : 0 < ∫ u, X u^2 ∂unitM) : 0 < tail X p := by
  by_contra! he
  have ht := le_antisymm he (h.nn hp)
  obtain ⟨hl,hr⟩ := h.bounds hp
  have hz : X p = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.mpr hp.2))
      (le_of_mul_le_mul_left ?_ hp.1)
    · linarith
    linarith
  have ha : (∫ u, |X u| ∂unitM) = 0 := by
    rw [←split h.int.abs p,tail]
    have hu : ∀ᵐ u ∂unitM, u ∈ I := ae_restrict_mem measurableSet_Ioo
    have hl' : (∫ u in Iic p, |X u| ∂unitM) = ∫ u in Iic p, -X u ∂unitM := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Iic] with u h₁ h₂
      exact abs_of_nonpos ((h.mono h₁ hp h₂).trans_eq hz)
    have hr' : (∫ u in Ioi p, |X u| ∂unitM) = ∫ u in Ioi p, X u ∂unitM := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem measurableSet_Ioi] with u h₁ h₂
      exact abs_of_nonneg (hz.symm.trans_le (h.mono hp h₁ (le_of_lt h₂)))
    rw [hl',hr',integral_neg,h.low,ht,neg_zero,neg_zero,zero_add]
    exact ht
  have h₀ := (integral_eq_zero_iff_of_nonneg (fun u => abs_nonneg (X u)) h.int.abs).mp ha
  apply hv.ne'
  rw [←integral_zero ℝ ℝ (μ:=unitM)]
  apply integral_congr_ae
  filter_upwards [h₀] with u hu
  simp [abs_eq_zero.mp (show |X u| = 0 from hu)]

end Planar.Z9T