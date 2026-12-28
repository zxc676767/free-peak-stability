import MHEquality
import MHMeasure
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LX
open Dimension ND JS JGTV LH KL.Plane LB
variable {K P J : ℕ → Set (Space 2)} {d : ℕ → Set (Space 2) → ℝ}
  {s u v a M : ℝ} {U W : ℝ → ℝ} {c : ℕ → ℝ}
  {f : ℕ → Space 2 → ℝ} {z : ℕ → Space 2}
attribute [local instance] LB.unit_prob

theorem reference_zero (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W)
    (hf : Tendsto f atTop (near 2 s)) (z : ℕ → Space 2)
    (hc : ∀ᶠ i in atTop, c i ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun i => U (c i)*readout s u v (f i) (z i) (H s u v (f i) (z i) v))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  letI := ν_prob hs
  obtain ⟨⟨_,hU⟩,_⟩ := hu
  intro ε hε
  filter_upwards [hc,hf.eventually (near_estimate hs h (show 0<ε/5 by positivity))]
    with i hi he
  have hp := HP.quantile_pos hU hi
  have hl : U (c i) ≤ 2 := by
    linarith only [(hU.bounds _ (Ioo_subset_Icc_self hi)).2,hi.1]
  have hb := (he (z i) ∅).zero
  rw [aligned_abs] at hb
  rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact (mul_le_mul hl hb (abs_nonneg _) (by norm_num)).trans_lt (by linarith only [hε])

variable {e : ℕ → KG.E ≃L[ℝ] Space 2} {S : ℕ → LP.Data LP.base}
  {β : ℕ → LP.Index → ℝ}

/-- A criterion for genuinely varying boundary multipliers on the two
actual moving levels, with uniform testing and no further extraction. -/
theorem multiplier_iff (hs : 0<1+2*s) (h : Roots 2 s u v) (hu : QData s U W)
    (ha : Peak U W a) (hun : ∀ b, Peak U W b → b=a)
    (hf : Tendsto f atTop (near 2 s))
    (hm : ∀ᶠ i in atTop, Multiplier (H s u v (f i) (z i) v)
      (e i) (S i) (β i) U W (c i)) :
    let K := fun i => H s u v (f i) (z i) v
    let B := fun i => H s u v (f i) (z i) u
    let I := fun i => ∫ ω, β i ω*(S i).obs (e i ⁻¹' B i) ω ∂LP.base
    ∃ P J : ℕ → Set (Space 2),
      (∀ᶠ i in atTop, Test (K i) (P i) (J i) U W (c i) ∧
        I i/2 = U (c i)*(mixed (B i) (K i)-mixed (K i) (K i)) -
          (mixed (B i) (P i)-mixed (K i) (P i))) ∧
      (Tendsto (fun i => |I i|/(2*(Real.sqrt (V.errorV s (f i))*LH.span s u v (f i))))
        atTop (𝓝 (FG.objective U W a)) ↔
       Saturated K P (fun i => aligned s u v (f i) (z i) (P i)) U W c a) := by
  intro K B I
  obtain ⟨P,J,hpair⟩ := moving_pairing hs h hu hf hm
  refine ⟨P,J,hpair,?_⟩
  let r := fun i => Real.sqrt (V.errorV s (f i))*LH.span s u v (f i)
  let D := fun i => readout s u v (f i) (z i) (P i)
  let G := fun i => U (c i)*readout s u v (f i) (z i) (K i)
  have hz : Tendsto G atTop (𝓝 0) := reference_zero hs h hu hf z (hm.mono fun _ hi => hi.hc)
  have hr : ∀ᶠ i in atTop, 0<r i := by
    filter_upwards [hf.eventually (near_data 2 s),
      hf.eventually (near_cross (by decide) (by norm_num; exact hs) h)] with i hi hh
    exact mul_pos (Real.sqrt_pos.mpr hi.2) (sub_pos.mpr (LA.w_strict hh.2.1 h.lo h.hi))
  have he : (fun i => |I i|/(2*r i)) =ᶠ[atTop] fun i => |D i-G i| := by
    filter_upwards [hpair,hr] with i hi hr'
    have hi' : I i/2 = U (c i)*(mixed (B i) (K i)-mixed (K i) (K i)) -
          (mixed (B i) (P i)-mixed (K i) (P i)) := hi.2
    have hy : D i-G i = -(I i/2/r i) := by
      rw [hi']
      unfold D G readout B K r
      ring
    rw [hy,abs_neg,abs_div,abs_of_pos hr',abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [tendsto_congr' he,← moving_iff hs h hu ha hun hf (hpair.mono fun _ hi => hi.1)]
  have hd : Tendsto (fun i => |D i-G i|-|D i|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with i hi
    rw [dist_zero_right,Real.norm_eq_abs] at hi ⊢
    refine lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) ?_
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  constructor
  · intro ht
    simpa only [sub_zero,sub_sub_cancel,D] using ht.sub hd
  intro ht
  simpa only [zero_add,sub_add_cancel,D] using hd.add ht

end Planar.LX
