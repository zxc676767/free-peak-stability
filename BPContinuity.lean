import BPFamily

/-! Dominated convergence on the compact parameter square. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

theorem flat_cont (s : ℝ) (hb : b ∈ J) : ContinuousOn (flat s b) (Ioi 0) :=
  (T_continuous s).continuousOn.div
    (continuous_const.max (continuous_const.mul (T_continuous s))).continuousOn
    (fun _ hy => (den_pos s hb hy).ne')

theorem blend_cont (s u : ℝ) (hb : b ∈ J) : ContinuousOn (blend s b u) (Ioi 0) :=
  (continuousOn_const.mul (flat_cont s hb)).add continuousOn_const

theorem blend_params (s : ℝ) (hy : 0 < y) :
    ContinuousOn (fun p : ℝ × ℝ => blend s p.1 p.2 y) (J ×ˢ J) := by
  have h : ContinuousOn (fun p : ℝ × ℝ => flat s p.1 y) (J ×ˢ J) := by
    unfold flat
    exact continuousOn_const.div (continuous_fst.max
      ((continuous_const.sub continuous_fst).mul continuous_const)).continuousOn
      (fun p hp => (den_pos s hp.1 hy).ne')
  exact ((continuousOn_const.sub continuous_snd.continuousOn).mul h).add
    continuous_snd.continuousOn

theorem blend_moment (hs : 0 < 1+(n:ℝ)*s) (hk : k ≤ 2) :
    ContinuousOn (fun p : ℝ × ℝ => moment n (blend s p.1 p.2) k) (J ×ˢ J) := by
  unfold moment
  apply continuousOn_of_dominated (bound := fun y => Real.exp (-y)*(high s 1 y)^n*y^k)
  · intro p hp
    exact (moment_int (blend_arc s hp.1 hp.2) hs hk).aestronglyMeasurable
  · intro p hp
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    have h₁ := (blend_arc s hp.1 hp.2).pos _ hy
    have h₂ := blend_high s hp.1 hp.2 hy
    have hy' : 0 < y := hy
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  · exact moment_int (high_arc s zero_le_one) hs hk
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact (continuousOn_const.mul ((blend_params s hy).pow _)).mul continuousOn_const

theorem blend_avg (hs : 0 < 1+(n:ℝ)*s) :
    ContinuousOn (fun p : ℝ × ℝ => avg n (blend s p.1 p.2)) (J ×ˢ J) := by
  exact ((blend_moment hs (by decide : 1 ≤ 2)).div (blend_moment hs (by decide : 0 ≤ 2))
    (fun _ hp => (mass_pos (blend_arc s hp.1 hp.2) hs).ne')).sub continuousOn_const

theorem blend_var (hs : 0 < 1+(n:ℝ)*s) :
    ContinuousOn (fun p : ℝ × ℝ => var n (blend s p.1 p.2)) (J ×ˢ J) := by
  exact (((blend_moment hs (by decide : 2 ≤ 2)).div (blend_moment hs (by decide : 0 ≤ 2))
    (fun _ hp => (mass_pos (blend_arc s hp.1 hp.2) hs).ne')).sub
    (((blend_avg hs).add continuousOn_const).pow _)).sub continuousOn_const

theorem flat_avg (hs : 0 < 1+(n:ℝ)*s) :
    ContinuousOn (fun b => avg n (flat s b)) J := by
  have h := (blend_avg hs).comp (f:=fun t : ℝ => (t,(0:ℝ)))
    (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo _ J (J ×ˢ J) from fun t ht => ⟨ht,le_rfl,zero_le_one⟩)
  simpa only [Function.comp_def,blend_zero] using h

theorem shift_avg (hs : 0 < 1+(n:ℝ)*s) (hb : b ∈ J) :
    ContinuousOn (fun u => avg n (blend s b u)) J :=
  (blend_avg hs).comp (f:=fun t : ℝ => (b,t))
    (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hb,ht⟩)

end Planar.BP

