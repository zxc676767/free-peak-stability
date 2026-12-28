import JHDrop
import JHTailMoments

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem cut_mono (n : ℕ) : Monotone (cut n) :=
  fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) _

theorem F_mono (n : ℕ) : Monotone (F n) :=
  fun _ _ h => measureReal_mono fun _ hz => le_trans hz h

theorem tune (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ l r, l < r ∧ w l < b ∧ b < w r ∧
    ∀ᶠ n in atTop, 0 < n ∧ ∃ t ∈ Icc l r, 0 < cut n t ∧
      QC.Phi l/2 ≤ F n (cut n t) ∧ wn n t = b := by
  obtain ⟨l,hl⟩ := (w_bot.eventually (gt_mem_nhds hb.1)).exists
  obtain ⟨r,hr,hlr⟩ := ((w_top.eventually (lt_mem_nhds hb.2)).and (eventually_gt_atTop l)).exists
  refine ⟨l,r,hlr,hl,hr,?_⟩
  have he : QC.Phi l/2 < QC.Phi l := half_lt_self (phi_pos l)
  have ht := QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (-l)),
    (wn_limit l).eventually (gt_mem_nhds hl),(wn_limit r).eventually (lt_mem_nhds hr),
    (F_limit l).eventually (lt_mem_nhds he),cut_pos l] with n hn hl' ha hc hf hp
  change -l < Real.sqrt n at hl'
  have hi : Icc l r ⊆ Ioi (-Real.sqrt n) := fun t h =>
    lt_of_lt_of_le (show -Real.sqrt n < l by linarith only [hl']) h.1
  obtain ⟨t,ht,hw⟩ := intermediate_value_Icc hlr.le ((wn_cont hn).mono hi) (show b ∈ _ from
    ⟨ha.le,hc.le⟩)
  exact ⟨hn,t,ht,hp.trans_le (cut_mono n ht.1),le_trans hf.le (F_mono n (cut_mono n ht.1)),hw⟩

end Planar.JH
