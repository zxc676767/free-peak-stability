import TFPair

/-! Fubini for the unnormalized layers. Both weights and the resulting
pairings may have either sign. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

variable {α β : ℝ} {A : ℝ → ℝ}

def cutPow (n : ℕ) (a t : ℝ) := min (t^n) (a^n)

def Layers (I : Set ℝ) (n : ℕ) (X : ℝ → ℝ) (α β : ℝ) (A : ℝ → ℝ) :=
  ∀ t ∈ I, IntegrableOn (fun u => cutPow n (A u) t) (Ioi 0) ∧
    X t = α + β*t^n + ∫ u in Ioi (0:ℝ), cutPow n (A u) t

set_option maxHeartbeats 600000 in
theorem swap (hd : Dom I) (hx : Fit I n X) (hp : Good I n p) (ha : Measurable A)
    (ha' : ∀ u, 0 ≤ A u) (he : Layers I n X α β A) :
    IntegrableOn (fun u => mass I p (cutPow n (A u))) (Ioi 0) ∧
    mass I p X = α * mass I p (fun _ => 1) + β * mass I p (fun t => t^n) +
      ∫ u in Ioi (0:ℝ), mass I p (cutPow n (A u)) := by
  let μ := volume.restrict I
  let ν := volume.restrict (Ioi (0:ℝ))
  let f := fun t u => cutPow n (A u) t * p t
  have hm := hd.isOpen.measurableSet
  have hi₀ := hp.int hd
  have hi₁ := (fit_pow hd n).integrable hd hp
  have hi₂ := hx.integrable hd hp
  have hi₃ : Integrable (fun t => α*p t + β*(t^n*p t)) μ :=
    (hi₀.integrable.const_mul α).add (hi₁.integrable.const_mul β)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hh : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν) :=
      ((measurable_fst.pow_const n).min
        ((ha.comp measurable_snd).pow_const n)).aestronglyMeasurable.mul
        hi₀.aestronglyMeasurable.fst
    refine (integrable_prod_iff hh).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem hm] with t ht
      change Integrable (fun u => cutPow n (A u) t * p t) ν
      exact (he t ht).1.integrable.mul_const (p t)
    refine (hi₂.integrable.sub hi₃).abs.congr ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    have hnn (u : ℝ) : 0 ≤ cutPow n (A u) t :=
      le_min (pow_nonneg (hd.pos _ ht).le n) (pow_nonneg (ha' u) n)
    simp only [Pi.sub_apply,Function.uncurry,f,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (hnn _),integral_mul_const]
    rw [show X t * p t - (α*p t+β*(t^n*p t)) = (X t-(α+β*t^n))*p t by ring,
      abs_mul,(he _ ht).2,add_sub_cancel_left,abs_of_nonneg (integral_nonneg hnn)]
  refine ⟨hf.integral_prod_right,?_⟩
  have hj : Integrable (fun t => ∫ u, f t u ∂ν) μ := hf.integral_prod_left
  have hs := integral_integral_swap (f:=f) hf
  calc
    mass I p X = ∫ t, (α*p t+β*(t^n*p t)) + (∫ u, f t u ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hm] with t ht
      unfold f ν
      rw [integral_mul_const,(he t ht).2]
      ring
    _ = _ := by
      rw [integral_add hi₃ hj,integral_add (hi₀.integrable.const_mul α)
        (hi₁.integrable.const_mul β),integral_const_mul,integral_const_mul,hs]
      simp only [mass,one_mul,μ,ν,f]

end Planar.TF
