import BPLaplace
import BLModel

/-! All polynomial moments of the reference variables and the lifted mean and variance. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem pow_integrable (hx : Measurable X) (hnn : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hu : 0 < u) (hi : Integrable (fun x => Real.exp (u*X x)) μ) (k : ℕ) :
    Integrable (fun x => X x ^ k) μ := by
  apply (hi.const_mul ((k.factorial:ℝ) / u^k)).mono' (hx.pow_const k).aestronglyMeasurable
  filter_upwards [hnn] with x h
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have e := Real.pow_div_factorial_le_exp _ (mul_nonneg hu.le h) k
  rw [mul_pow,div_le_iff₀ hf] at e
  rw [Real.norm_of_nonneg (pow_nonneg h _),div_mul_eq_mul_div,le_div_iff₀ (pow_pos hu _),
    mul_comm, mul_comm (k.factorial:ℝ)]
  exact e

theorem Z_nn [IsProbabilityMeasure μ] (hnn : ∀ᵐ x ∂μ, 0 ≤ X x) :
    ∀ᵐ z ∂μ.prod noise, 0 ≤ Z X z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnn,
    Measure.quasiMeasurePreserving_snd.ae noise_nonneg] with z hz hu
  exact add_nonneg hz hu

theorem ref_poly (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (k : ℕ) :
    Integrable (fun x => W n s x ^ k) (cube n) ∧
    Integrable (fun z => Z (W n s) z ^ k) ((cube n).prod noise) ∧
    Integrable (fun y => p (cube n) (W n s) y * y^k) := by
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min zero_lt_one hs)
  have hx := W_measurable n s
  have hZ : Measurable (Z (W n s)) := (hx.comp measurable_fst).add measurable_snd
  have hi := pow_integrable hZ (Z_nn (Ref.W_nonneg hs)) hu (Z₀_exp_int hn hs hu') k
  exact ⟨pow_integrable hx (Ref.W_nonneg hs) hu (ref_exp_int hn hs hu') k,hi,
    (weighted_iff hx (show Measurable (fun t : ℝ => t^k) by fun_prop)).mpr hi⟩

theorem Z₀_stats (hs : 0 < 1+(n:ℝ)*s) :
    (∫ z, Z (W n s) z ∂(cube n).prod noise) = 1 + Center.mu n s ∧
    (∫ z, (Z (W n s) z - (1+Center.mu n s))^2 ∂(cube n).prod noise) = 1 + sigma2 n s := by
  have hm := Z_mean (Ref.W_integrable hs)
  rw [Ref.W_mean hs,add_comm] at hm
  have hv := BL.lift_variance (Ref.W_integrable hs) (Ref.W_second_integrable hs)
  rw [hm,Ref.W_mean hs,Ref.W_variance hs,add_comm (sigma2 n s)] at hv
  exact ⟨hm,hv⟩

end Planar.BP

