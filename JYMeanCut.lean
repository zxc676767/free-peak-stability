import JYCentral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center TA
variable {v r : ℕ → ℝ}

def aμ (n : ℕ) (s : ℝ) := T s (mu n s)
def bμ (n : ℕ) (s : ℝ) := TL.b n s (aμ n s)

theorem aμ_mem (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) : aμ n s ∈ BP.interval s :=
  MT.T_mem _ (mu_pos hn hs)

theorem std_aμ (h : TS.Reg v) :
    Tendsto (fun n => TS.std n (v n) (aμ n (v n))) atTop (𝓝 0) := by
  have hl := h.shift.sub (tau_large h.zero h.grow).inv_tendsto_atTop
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [h.good] with n hn
  rw [TS.std,aμ,time_T,TS.shift,show TF.referenceMean _ _ _ _ = _ from mean0_eq hn.2,
    Pi.inv_apply,← one_div,← sub_div]
  ring

theorem F_aμ (h : TS.Reg v) :
    Tendsto (fun n => TL.F n (v n) (aμ n (v n))) atTop (𝓝 (1/2)) := by
  have hl := central_cut h (h.good.mono (fun _ hn => aμ_mem hn.1 hn.2)) (std_aμ h)
  rwa [TG.H_zero,show TG.K⁻¹*(TG.K/2)=1/2 from by have hp := TG.K_pos;field_simp] at hl

/-- No additional distribution-function assumption is needed at the mean. -/
theorem cutoff_bounded_reg (h : TS.Reg v) :
    ∀ᶠ n : ℕ in atTop,
      BP.time (v n) (bμ n (v n)) - mu n (v n) ∈ Icc (0:ℝ) 12 :=
  cutoff_bounded h.zero (h.good.mono (fun _ hn => hn.2)) (F_aμ h)

theorem std_bμ (h : TS.Reg v) :
    Tendsto (fun n => TS.std n (v n) (bμ n (v n))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => (BP.time (v n) (bμ n (v n)) - mu n (v n)) / tau n (v n))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tau_large h.zero h.grow).const_div_atTop 12) ?_ ?_
    · filter_upwards [h.good,cutoff_bounded_reg h] with n hn hb
      exact div_nonneg hb.1 (tau_pos hn.1 hn.2).le
    filter_upwards [h.good,cutoff_bounded_reg h] with n hn hb
    exact div_le_div_of_nonneg_right hb.2 (tau_pos hn.1 hn.2).le
  have hl := (std_aμ h).add h₁
  rw [add_zero] at hl
  apply hl.congr
  intro n
  rw [TS.std,aμ,time_T,TS.std]
  ring

theorem F_bμ (h : TS.Reg v) :
    Tendsto (fun n => TL.F n (v n) (bμ n (v n))) atTop (𝓝 (1/2)) := by
  have hl := central_cut h (h.good.mono (fun _ hn =>
    TL.b_mem hn.1 hn.2 (mem_insert_of_mem _ (aμ_mem hn.1 hn.2)))) (std_bμ h)
  rwa [TG.H_zero,show TG.K⁻¹*(TG.K/2)=1/2 from by have hp := TG.K_pos;field_simp] at hl

end Planar.JY
