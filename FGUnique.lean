import FGGeometric

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FG
variable {a b u v x y X U : ℝ} {F L : ℝ → ℝ}

private theorem interval_nn (hF : StrictConcaveOn ℝ (Icc (-1:ℝ) 1) F)
    (hl : 0 ≤ F (-1)) (hr : 0 ≤ F 1) : ∀ c ∈ Icc (-1:ℝ) 1, 0 ≤ F c := by
  intro c hc
  have ha : 0 ≤ (1-c)/2 := by linarith only [hc.2]
  have hb : 0 ≤ (1+c)/2 := by linarith only [hc.1]
  have h := hF.concaveOn.2 (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    (right_mem_Icc.mpr (by norm_num)) ha hb (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-c)/2*(-1)+(1+c)/2*1=c by ring] at h
  exact (add_nonneg (mul_nonneg ha hl) (mul_nonneg hb hr)).trans h

/-- Strict concavity alone and endpoint data force a unique positive interior optimum. -/
theorem unique_maximizer (hcF : ContinuousOn F (Icc (-1:ℝ) 1))
    (hcL : ContinuousOn L (Icc (-1:ℝ) 1))
    (hF : StrictConcaveOn ℝ (Icc (-1:ℝ) 1) F)
    (hL : StrictConcaveOn ℝ (Icc (-1:ℝ) 1) L)
    (fl : F (-1) = 0) (fr : F 1 = 0) (ll : 0 ≤ L (-1)) (lr : 0 ≤ L 1) :
    ∃! c : ℝ, c ∈ Ioo (-1:ℝ) 1 ∧ 0 < objective F L c ∧
      IsMaxOn (objective F L) (Icc (-1:ℝ) 1) c := by
  have ho := objective_strict hF hL (interval_nn hF fl.ge fr.ge) (interval_nn hL ll lr)
  have hm : MapsTo (fun x : ℝ => -x) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1) := fun _ h => neg_mem h
  have hn : ContinuousOn (fun x : ℝ => -x) (Icc (-1:ℝ) 1) := continuous_neg.continuousOn
  have hc : ContinuousOn (objective F L) (Icc (-1:ℝ) 1) :=
    hcF.inf (((hcF.comp hn hm).mul (hcL.comp hn hm)).sqrt)
  have h₀ : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  obtain ⟨c,hc',hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc
  have hl : objective F L (-1) = 0 := by simp [objective,fl,fr]
  have hr : objective F L 1 = 0 := by simp [objective,fl,fr]
  have hp : 0 < objective F L 0 := by
    have h := ho.2 (left_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
      (right_mem_Icc.mpr (by norm_num)) (by norm_num) (half_pos one_pos)
      (half_pos one_pos) (by norm_num)
    norm_num [smul_eq_mul,hl,hr] at h
    exact h
  have hp' : 0 < objective F L c := hp.trans_le (hmax h₀)
  have hi : c ∈ Ioo (-1:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hc'.1 ?_,lt_of_le_of_ne hc'.2 ?_⟩
    · rintro rfl
      exact hp'.ne' hl
    rintro rfl
    exact hp'.ne' hr
  refine ⟨c,⟨hi,hp',hmax⟩,?_⟩
  rintro d ⟨hd,_,hd'⟩
  exact ho.eq_of_isMaxOn hd' hmax (Ioo_subset_Icc_self hd) hc'

end Planar.FG

