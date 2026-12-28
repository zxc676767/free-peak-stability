import BEOCoercive
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEO
open Dimension NP NJ OP OQ
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}

theorem fit_zero (s c : ℝ) (K : Set (Space n)) (C : Set (Dir n)) :
    fit s c K 0 C 0 0=0 := by
  simp [fit,YJ.residual,fee,BBX.contact,BBX.ordinary]

theorem control (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n))
    (hC : NullMeasurableSet C (σ n)) (hR : 0<R) (h : ∀ ω, power K ω ≤ R)
    (hL : (∫ ω, |F ω| ∂σ n)≤L) (hz : fit s c K F C b x ≤ fit s c K F C 0 0) :
    fit s c K 0 C b x ≤ 2*(R*L*cap n s c) := by
  have hp := prices hn hs hc
  have hu (b x) := fit_lip hn hs hc hk hi hf (show Integrable (0:Dir n → ℝ) (σ n) from integrable_zero ..) hC h b x
  simp only [Pi.zero_apply,sub_zero] at hu
  have hh := (abs_le.mp (hu b x)).1
  have ht := (abs_le.mp (hu 0 0)).2
  rw [fit_zero,sub_zero] at ht
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hR.le) (hp.1.le.trans hp.2)
  linarith only [hh,ht,hz,hm]

theorem attained [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hc : c∈Ioo (-1:ℝ) 1) (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Integrable F (σ n)) (hC : NullMeasurableSet C (σ n)) :
    ∃ z : ℝ × Space n, fit s c K F C z.1 z.2=value s c K F C := by
  obtain ⟨H,hH,hw⟩ := OR.bound_power hk (fun _ => hk) (OQ.constant_near K)
    (Eventually.of_forall fun _ => hi)
  obtain ⟨_,hw'⟩ := hw.exists
  obtain ⟨R,hR,hb⟩ := zero_ball hn hs hc hk hi hC (2*(H*(∫ ω, |F ω| ∂σ n)*cap n s c))
  have h₀ := mem_closedBall_self (x:=(0:ℝ × Space n)) hR.le
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℝ × Space n) R).exists_isMinOn ⟨0,h₀⟩
    (fit_continuous hn hs hc hk hi hf hC).continuousOn
  refine ⟨z,le_antisymm (le_ciInf fun b => le_ciInf fun x => ?_)
    (value_le hn hs hc K F C _ _)⟩
  by_cases h : fit s c K F C b x ≤ fit s c K F C 0 0
  · have hu := hb (b,x) (control hn hs hc hk hi hf hC hH hw' le_rfl h)
    exact hz (show (b,x) ∈ closedBall (0:ℝ × Space n) R by
      rw [mem_closedBall,dist_zero_right];exact hu.le)
  exact (hz h₀).trans (le_of_not_ge h)

end Planar.BEO
