import JYBounded
import TSAsymptotic

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

open Center TA
variable {v r : ℕ → ℝ}

theorem mean0_eq (hs : 0 < 1+(n:ℝ)*s) : TS.mean0 n s = mu n s + 1 := by
  have h : normC n s * moment n (T s) 1 = mu n s + 1 := by
    rw [ref_integrals hs]
    simp only [pow_one,p_mean (W_measurable n s) (Ref.W_integrable hs),Ref.W_mean hs]
  rw [← h,TS.mean0,TF.referenceMean,
    MT.weighted (fun t => BP.time s t * TF.T (BP.interval s) n (MT.weight s) t),
    moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [time_T,TL.T_eq hs]
  ring

theorem P_nonneg (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) : 0 ≤ TS.P n s y := by
  rw [TS.P,TL.T_eq hs]
  exact mul_nonneg (mul_nonneg (tilted_exact hs).1.le (pow_nonneg (T_pos s hy).le _))
    (Real.exp_pos _).le

theorem P_vanish (h : TS.Reg v) (hr : ∀ᶠ n in atTop, 0 < r n) :
    Tendsto (fun n => TS.P n (v n) (r n)) atTop (𝓝 0) := by
  have he := h.peak.mul_const (Real.exp 1)
  rw [zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [h.good,hr] with n hn hq using P_nonneg hn.2 hq
  filter_upwards [h.good,hr,h.local_limit.2] with n hn hq hb
  let x := (r n-TS.center n (v n)) / tau n (v n)
  have ht : TS.center n (v n) + tau n (v n)*x = r n := by
    unfold x
    rw [mul_div_cancel₀ _ (tau_pos hn.1 hn.2).ne',add_sub_cancel]
  have hh := TS.scaled_P hn.1 hn.2 x
  rw [ht,indicator_of_mem (show r n ∈ Ioi 0 from hq)] at hh
  rw [hh]
  exact mul_le_mul_of_nonneg_left ((hb x).trans (Real.exp_le_exp.mpr
    (sub_le_self _ (by positivity)))) (P_nonneg hn.2 (TS.center_pos hn.1 hn.2))

theorem F_identity (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hy : 0 < y) :
    TL.F n s (T s y) = TS.head n s (T s y) + TS.P n s y := by
  rw [← TL.F_eq hn hs (mem_insert_of_mem _ (MT.T_mem s hy))]
  exact (TF.lower_lift hn hs hy).1

theorem central_cut (h : TS.Reg v) (hr : ∀ᶠ n in atTop, r n ∈ BP.interval (v n))
    (hx : Tendsto (fun n => TS.std n (v n) (r n)) atTop (𝓝 x)) :
    Tendsto (fun n => TL.F n (v n) (r n)) atTop (𝓝 (TG.K⁻¹*TG.H x)) := by
  have hu := (h.cuts tendsto_id (r:=r) hr hx).1
  have hp := P_vanish (r:=fun n => BP.time (v n) (r n)) h (hr.mono fun _ ht => MT.time_pos ht)
  have hl := hu.add hp
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [h.good,hr] with n hn ht
  have he := F_identity hn.1 hn.2 (MT.time_pos ht)
  rw [T_time ht] at he
  exact he.symm

end Planar.JY
