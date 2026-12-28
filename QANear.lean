import QABase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QA
open Dimension NP NJ OP OT OQ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)}
  {ε M : ℝ}

def Controlled (A B K : Set (Space n)) (M ε : ℝ) :=
  ∀ ω, |coef n (radial A ω) (radial B ω)|≤M ∧
    |coef n (radial A ω) (radial B ω)-(n:ℝ)*power K ω|≤ε

theorem controlled (hn : 0<n) (hk : PR.Solid K) (hz : 0∈interior K)
    (hs : ∀ j, PR.Solid (S j)) (hh : ∀ j, PR.Solid (H j))
    (hS : Near K S) (hH : Near K H) :
    ∃ M : ℝ, ∀ ε>0, ∀ᶠ j in atTop, Controlled (S j) (H j) K M ε ∧
      Controlled (H j) (S j) K M ε := by
  have hc : Continuous (radial K) :=
    ((continuous_gauge hk.convex (mem_interior_iff_mem_nhds.mp hz)).comp
      continuous_subtype_val).inv₀ fun ω => (gauge_good hk hz (dir_nz ω)).ne'
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hQ := (isCompact_closedBall (0:ℝ) (R+1)).prod (isCompact_closedBall (0:ℝ) (R+1))
  obtain ⟨L,hL⟩ := hQ.exists_bound_of_continuousOn (coef_cont n).continuousOn
  refine ⟨L,fun ε he => ?_⟩
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hQ.uniformContinuousOn_of_continuous (coef_cont n).continuousOn) ε he
  have hb (ω : Dir n) {x : ℝ} (h : |x-radial K ω| ≤ min 1 δ) :
      x ∈ closedBall (0:ℝ) (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    have ha := norm_add_le (x-radial K ω) (radial K ω)
    rw [sub_add_cancel,Real.norm_eq_abs (x-radial K ω)] at ha
    linarith only [ha,hR ω (mem_univ _),h.trans (min_le_left _ _)]
  have hw (ω : Dir n) {x y : ℝ} (hx : |x-radial K ω| ≤ min 1 δ)
      (hy : |y-radial K ω| ≤ min 1 δ) :
      |coef n x y|≤L ∧ |coef n x y-(n:ℝ)*power K ω|≤ε := by
    have hm := mk_mem_prod (hb ω hx) (hb ω hy)
    have hk' := hb ω (x:=radial K ω) (by rw [sub_self,abs_zero];positivity)
    have ha := hL _ hm
    have hd' : dist (x,y) (radial K ω,radial K ω) ≤ δ := by
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
      exact ⟨hx.trans (min_le_right _ _),hy.trans (min_le_right _ _)⟩
    have he' := hδ _ hm _ (mk_mem_prod hk' hk') hd'
    rw [Real.dist_eq,coef_diag hn] at he'
    rw [Real.norm_eq_abs] at ha
    exact ⟨ha,he'⟩
  have hp : 0<min 1 δ := by positivity
  filter_upwards [radial_near hk hz hs hS hp,radial_near hk hz hh hH hp] with j hj hj'
  exact ⟨fun ω => hw ω (hj ω) (hj' ω),fun ω => hw ω (hj' ω) (hj ω)⟩

end Planar.QA
