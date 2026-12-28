import ICYLaw
import IDEDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- At the balancing quantile, the fee evaluated on the actual gauge realizes
the finite-dimensional optimum for this residual. -/
theorem actual_best (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K)
    (hz : 0∈interior K) (hp : p∈K) (hi : Integrable R (σ n)) (hf : ICX.Factored K R)
    (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c (YJ.plus (IBF.weight K) R)
      (YJ.minus ((IBF.weight K).restrict (supportMask K p)ᶜ) R)
      (YJ.minus ((IBF.weight K).restrict (supportMask K p)) R)) :
    Integrable (actual K p s c R) (IBF.weight K) ∧
    (∫ ω, actual K p s c R ω ∂IBF.weight K) =
      IDE.value n s (IBF.weight K) (supportMask K p) R := by
  obtain ⟨ht,he⟩ := actual_law hn hs hk hz hp hi hf c
  have hr := (ICX.weight_int_iff hk hz).mpr hi
  have hm := (mask_compact hz hk p).measurableSet
  have hu := IDE.calibrated hn hs hc hr hm hb
  exact ⟨ht,he.trans ((IDE.exact hn hs hc hr hm hb hu).2.mpr
    (Eventually.of_forall fun _ => ⟨rfl,rfl⟩))⟩

theorem best_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K)
    (hz : 0∈interior K) (hp : p∈K) (hi : Integrable R (σ n)) (hf : ICX.Factored K R) :
    ∃ c∈Ioo (-1:ℝ) 1, Integrable (actual K p s c R) (IBF.weight K) ∧
      (∫ ω, actual K p s c R ω ∂IBF.weight K) = IDE.value n s (IBF.weight K) (supportMask K p) R ∧
      Integrable (trial K p s c R) (σ n) ∧ Approximable K p (trial K p s c R) := by
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (YJ.plus_nn (IBF.weight K) R)
    (YJ.minus_nn ((IBF.weight K).restrict (supportMask K p)ᶜ) R)
    (YJ.minus_nn ((IBF.weight K).restrict (supportMask K p)) R)
  obtain ⟨ht,he⟩ := actual_best hn hs hk hz hp hi hf hc hb
  exact ⟨c,hc,ht,he,trial_approx hn hs hc hk hz hp hi hf⟩

end Planar.ICY
