import QANear

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QA
open Dimension NP NJ OP OT OQ
variable {n : ℕ} {S H K : Set (Space n)} {F : Dir n → ℝ} {ω : Dir n}
  {ε M d : ℝ}

private theorem one_side (hs : PR.Solid S) (hz : 0∈interior S)
    (hh : PR.Solid H) (h₀ : 0∈interior H) (ht : Touch S ω.1 (nu S 0 ω)) (hd : 0<d)
    (he : 0<ε) (hc : Controlled S H K M ε) (F : Dir n → ℝ) :
    (n:ℝ)*power K ω*F ω - (power S ω-power H ω)/d ≤
      ε*(1+|F ω|)^2 + M^2/ε * OQ.loss 2 S H S 0 d F ω :=
  scalar he (hc ω).1 (hc ω).2 (support_lower hs hz hh h₀ ht hd)

theorem error_point (hs : PR.Solid S) (hz : 0∈interior S)
    (hh : PR.Solid H) (h₀ : 0∈interior H) (hd : 0<d)
    (he : 0<ε) (hc : Controlled S H K M ε) (hc' : Controlled H S K M ε) (F : Dir n → ℝ) :
    ∀ᵐ ω ∂σ n, |(power S ω-power H ω)/d - (n:ℝ)*power K ω*F ω| ≤
      ε*(1+|F ω|)^2 + M^2/ε * (OQ.loss 2 S H S 0 d F ω+OQ.loss 2 H H S 0 d F ω) := by
  filter_upwards [sphere_touch hs hz,sphere_touch hh h₀] with ω hω hω'
  have ha := one_side hs hz hh h₀ hω hd he hc F
  have hb := one_side hh h₀ hs hz hω' hd he hc' (-F)
  have heq : OQ.loss 2 H S H 0 d (-F) ω = OQ.loss 2 H H S 0 d F ω := by
    rw [OQ.loss,OQ.loss,Pi.neg_apply,←neg_sub (supVal S _),neg_div,neg_sub_neg,abs_sub_comm]
  rw [heq,Pi.neg_apply,abs_neg,←neg_sub (power S ω) (power H ω),neg_div] at hb
  have hnn (C : Set (Space n)) : 0 ≤ M^2/ε*OQ.loss 2 C H S 0 d F ω :=
    mul_nonneg (by positivity) (sq_nonneg _)
  rw [abs_le,mul_add (M^2/ε)]
  constructor <;> linarith only [ha,hb,hnn S,hnn H]

theorem error_integral [Nontrivial (Space n)] (hs : PR.Solid S) (hz : 0∈interior S)
    (hh : PR.Solid H) (h₀ : 0∈interior H) (hd : 0<d)
    (he : 0<ε) (hc : Controlled S H K M ε) (hc' : Controlled H S K M ε) (hf : Good 2 F) :
    (∫ ω, |(power S ω-power H ω)/d - (n:ℝ)*power K ω*F ω| ∂σ n) ≤
      ε*(∫ ω, (1+|F ω|)^2 ∂σ n) + M^2/ε * (error 2 S H S 0 d F + error 2 H H S 0 d F) := by
  have hS := OR.integrable_loss hh hs hs hz hf d
  have hH := OR.integrable_loss hh hs hh h₀ hf d
  have hi : Integrable (fun ω => OQ.loss 2 S H S 0 d F ω+OQ.loss 2 H H S 0 d F ω) (σ n) :=
    hS.add hH
  rw [error,error,←integral_add hS hH,←integral_const_mul,←integral_const_mul,
    ←integral_add ((hf.2 1).const_mul _) (hi.const_mul _)]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (((hf.2 1).const_mul _).add (hi.const_mul _))
    (error_point hs hz hh h₀ hd he hc hc' F)

end Planar.QA
