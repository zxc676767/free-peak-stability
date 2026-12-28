import VModel

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


theorem lift_int (h : Law s f) : IntegrableOn (lift f) (Ioi 0) := by
  letI := h.sampling_prob
  exact (CX.p_int _ (CX.info_meas h)).integrableOn

theorem flat_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    IntegrableOn (flat n s c) (Ioi 0) := by
  obtain ⟨g,hg,_,hp,_⟩ := BL.realize hn hs one_pos (high_arc s hc)
  exact (lift_int hg).congr_fun (flat_law hg hn hp) measurableSet_Ioi

theorem tv_nn (p q : ℝ → ℝ) : 0 ≤ tv p q :=
  div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)

theorem model_triangle (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hc : 0 ≤ c) :
    TD.dist s f ≤ tv (lift f) (flat n s c) + dist n s c := by
  have hp := lift_int h
  have hq := flat_int hn hs hc
  have hr := flat_int hn hs (le_refl 0)
  rw [← tv_law h hn hs,tv,dist,tv,tv,← add_div]
  have e := integral_add (hp.integrable.sub hq).abs (hq.integrable.sub hr).abs
  simp only [Pi.sub_apply] at e
  unfold ref
  rw [← e]
  refine div_le_div_of_nonneg_right (integral_mono (hp.integrable.sub hr).abs
    ((hp.integrable.sub hq).abs.add (hq.integrable.sub hr).abs) ?_) (by norm_num)
  exact fun y => abs_sub_le _ _ _

end Planar.V
