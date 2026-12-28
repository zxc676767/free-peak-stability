import JHLaw
import QGGamma
import QSThreshold

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


theorem U_cdf (hn : 0 < n) (t : ℝ) :
    (raw n).real {z | U n z ≤ t} = F n ((n:ℝ) + Real.sqrt n * t) := by
  have hp : 0 < Real.sqrt (n:ℝ) := by positivity
  have he : {z | U n z ≤ t} = {z | S n z ≤ (n:ℝ) + Real.sqrt n * t} := by
    ext z
    simp only [mem_setOf_eq,U,div_le_iff₀ hp,sub_le_iff_le_add]
    rw [mul_comm,add_comm]
  rw [he,F]

theorem F_error (hn : 0 < n) (t : ℝ) :
    |F n ((n:ℝ) + Real.sqrt n * t) - QC.Phi t| ≤ QG.constant / Real.sqrt n := by
  have h : F n ((n:ℝ)+Real.sqrt n*t) =
      (Center.cube n).real {x | Center.W n 0 x - (n:ℝ) ≤ Real.sqrt (n:ℝ)*t} := by
    have he : {x | Center.W n 0 x - (n:ℝ) ≤ Real.sqrt (n:ℝ)*t} =
        Center.W n 0 ⁻¹' Iic ((n:ℝ)+Real.sqrt n*t) := by
      ext z
      simp only [mem_setOf_eq,mem_preimage,mem_Iic,sub_le_iff_le_add,add_comm (n:ℝ)]
    rw [he,← map_measureReal_apply (Center.W_measurable _ _) measurableSet_Iic,← S_cube,
      map_measureReal_apply (S_meas n) measurableSet_Iic]
    rfl
  rw [h]
  exact QG.gamma_error hn t

theorem F_limit (t : ℝ) :
    Tendsto (fun n : ℕ => F n ((n:ℝ)+Real.sqrt n*t)) atTop (𝓝 (QC.Phi t)) := by
  have h := (QS.sqrt_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop QG.constant
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  exact F_error hn t

theorem Phi_zero : QC.Phi 0 = 1/2 := by
  rw [QC.Phi,TG.H_zero]
  field_simp [TG.K_pos.ne']
  ring

theorem F_center : Tendsto (fun n => F n n) atTop (𝓝 (1/2)) := by
  simpa only [mul_zero,add_zero,Phi_zero] using F_limit 0

theorem F_lb : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ F n n := by
  have h (m : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ n : ℕ, 0 < n → n ≤ m → c ≤ F n n := by
    induction m with
    | zero => exact ⟨1/4,by norm_num,le_rfl,fun _ _ _ => by omega⟩
    | succ m ih =>
      obtain ⟨c,hc,hc',g⟩ := ih
      refine ⟨min c (F (m+1) (m+1 : ℕ)),lt_min hc (F_pos (by omega)),
        (min_le_left _ _).trans hc',?_⟩
      intro n hn hnm
      rcases hnm.eq_or_lt with h'|h'
      · subst n;exact min_le_right _ _
      exact (min_le_left _ _).trans (g n hn (by omega))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (F_center.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/4<1/2)))
  obtain ⟨c,hc,hc',hc''⟩ := h m
  refine ⟨c,hc,fun n hn => ?_⟩
  rcases le_total n m with hnm|hmn
  · exact hc'' n hn hnm
  exact hc'.trans (hm _ hmn).le

end Planar.JH
