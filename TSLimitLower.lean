import TSLower
import TSCuts

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.TS
open BP Dimension ND MT
variable {n : ℕ} {s a m x y z C : ℝ} {f : Space n → ℝ}


open TA TG
variable {u : ℕ → ℝ} {φ : ℕ → ℕ}

theorem Reg.peak (h : Reg u) :
    Tendsto (fun n => TS.peak n (u n)) atTop (𝓝 0) := by
  apply (h.height.div_atTop (tau_large h.zero h.grow)).congr'
  filter_upwards [h.good] with n hn
  exact mul_div_cancel_right₀ _ (tau_pos hn.1 hn.2).ne'

theorem Reg.at_center (h : Reg u) :
    Tendsto (fun n => numerator n (u n)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun n => denominator n (u n)) atTop (𝓝 TG.K⁻¹) := by
  have hh := h.cuts tendsto_id (r:=fun n => scale n (u n))
    (h.good.mono (fun _ hn => scale_mem hn.1 hn.2)) (x:=0) (by simp only [id_eq,std_center];exact tendsto_const_nhds)
  simp only [id_eq,TG.H_zero,TG.G_zero,mul_one] at hh
  rw [show TG.K⁻¹*(TG.K/2)=1/2 from by have hp := TG.K_pos;field_simp] at hh
  constructor
  · have e := hh.1.mul (((tendsto_const_nhds (x:=(1:ℝ))).sub hh.1).sub h.peak)
    norm_num at e ⊢
    exact e
  have e := hh.2.add ((h.shift.sub (tau_large h.zero h.grow).inv_tendsto_atTop).mul h.peak)
  simpa only [sub_zero,zero_mul,add_zero] using e

theorem Reg.lower (h : Reg u) (hc : C < TG.K / 4) :
    ∀ᶠ n in atTop, C < scaled n (u n) := by
  obtain ⟨hn,hd⟩ := h.at_center
  have e := hn.div hd (inv_pos.mpr TG.K_pos).ne'
  rw [show 1/4 / TG.K⁻¹ = TG.K / 4 by rw [div_inv_eq_mul];ring] at e
  filter_upwards [e.eventually (eventually_gt_nhds hc),
    hd.eventually (eventually_gt_nhds (inv_pos.mpr TG.K_pos)),h.good] with n he hp hg
  exact lt_of_lt_of_le he ((div_le_iff₀ hp).mpr (lower_bound hg.1 hg.2))

end Planar.TS
