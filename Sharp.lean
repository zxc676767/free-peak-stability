import Identity
import Cdf
import Witness

/-! # Proposition 8.4 as an inequality on probability laws.
Moments here are defined in Layer.lean from μ and μ.prod μ, without a regularity
hypothesis on the law. The optimization quantifies over all probability measures
on ℝ concentrated on [0,1]. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
variable {f g : ℝ → ℝ}

theorem pi_congr (q : ℝ) (he : ∀ t ∈ Ioo (0:ℝ) 1, f t = g t) : piM q f = piM q g := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [he t ht]

theorem rho_congr (q : ℝ) (he : ∀ t ∈ Ioo (0:ℝ) 1, f t = g t) : rho q f = rho q g := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [he t ht]

theorem nice_cdfL (μ : Measure ℝ) [IsProbabilityMeasure μ] : Nice (cdfL μ) :=
  nice_mem (cdfL_measurable μ) (fun t _ => cdfL_mem μ t)

theorem hinge_cont {x c : ℝ} :
    ContinuousOn (fun t => c * hinge x t) (Ioo (0:ℝ) 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold hinge
  fun_prop (disch := exact ht.1.ne')

variable (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) (hq : 0 < q)
include hs hq

theorem exact_gap :
    momW μ q - sharpC q * momH μ q ^ 2 =
      piM q (fun t => residual q (sharpC q * momH μ q) (cdfL μ) t ^ 2) +
      2 * (sharpC q * momH μ q) * contact q (xi q) (cdfL μ) := by
  rw [← layer_W hs hq, ← layer_H hs hq]
  exact gap_identity hq (nice_cdfL μ) _ rfl

theorem aux_sharp : sharpC q * momH μ q ^ 2 ≤ momW μ q := by
  rw [← layer_W hs hq, ← layer_H hs hq]
  apply profile_sharp hq (nice_cdfL μ) (fun t _ => (cdfL_mem μ t).1)
  rw [layer_H hs hq]
  exact momH_nonneg hs hq

theorem endpoints_zero (he : ∀ᵐ t ∂μ, t = 0 ∨ t = 1) : momW μ q = 0 := by
  let c := cdfL μ (1/2)
  have e : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * 1 := by
    intro t ht
    rw [mul_one]
    exact cdfL_endpoints he t ht
  have es : ∀ t ∈ Ioo (0:ℝ) 1, (cdfL μ t)^2 = c^2 * 1 := by
    intro t ht
    rw [e t ht]; ring
  rw [← layer_W hs hq, pi_congr (f := fun t => (cdfL μ t)^2) (g := fun _ => c^2 * 1) q es,
    rho_congr (g := fun _ => c * 1) q e, pi_mul q (c^2) (fun _ => 1),
    rho_mul q c (fun _ => 1), piM_one hq, rho_one hq]
  ring

theorem hinge_moments {c : ℝ} (he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge (xi q) t) :
    momH μ q = c * (xi q / q)^2 ∧ momW μ q = c^2 * (xi q / q)^2 := by
  have hr := rho_congr (f := cdfL μ) (g := fun t => c * hinge (xi q) t) q he
  rw [rho_mul] at hr
  have ep : piM q (fun t => cdfL μ t ^ 2) =
      piM q (fun t => c^2 * (hinge (xi q) t)^2) := by
    apply pi_congr
    intro t ht
    rw [he t ht, mul_pow]
  constructor
  · rw [← layer_H hs hq, hr, pi_congr (g := fun t => c * hinge (xi q) t) q he,
      pi_mul, pi_hinge hq]
    ring
  · rw [← layer_W hs hq, hr, ep, pi_mul, hsq hq (xi_mem hq).1.le, pi_hinge hq, rho_hinge hq]
    ring

theorem aux_equality :
    momW μ q = sharpC q * momH μ q ^ 2 ↔
    (∀ᵐ t ∂μ, t = 0 ∨ t = 1) ∨
    (∃ c : ℝ, 0 < c ∧ c * (1 - xi q) ≤ 1 ∧
      ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge (xi q) t) := by
  constructor
  · intro heq
    rcases (momH_nonneg hs hq).eq_or_lt with h|h
    · exact Or.inl ((momH_eq_zero_iff hs hq).mp h.symm)
    right
    let c := sharpC q * momH μ q
    have he : ∀ t ∈ Ioo (0:ℝ) 1, cdfL μ t = c * hinge (xi q) t := by
      apply cdfL_ae_upgrade hinge_cont
      have ha := profile_eq_ae hq (nice_cdfL μ) (fun t _ => (cdfL_mem μ t).1)
        (by rw [layer_H hs hq]; exact h) (by rw [layer_W hs hq, layer_H hs hq, heq])
      rw [layer_H hs hq] at ha
      exact ha
    exact ⟨c, mul_pos (sharp_pos hq) h, cdfL_scale_bound (xi_mem hq) he, he⟩
  · rintro (he|⟨c, _, _, he⟩)
    · rw [endpoints_zero hs hq he, (momH_eq_zero_iff hs hq).mpr he]
      ring
    · obtain ⟨hh,hw⟩ := hinge_moments hs hq he
      rw [hh,hw]
      linear_combination -c^2 * (xi q/q)^2 * sharp_cancel hq

theorem old_equality :
    momW μ q = (1+q) * momH μ q ^ 2 ↔ ∀ᵐ t ∂μ, t = 0 ∨ t = 1 := by
  constructor
  · intro he
    apply (momH_eq_zero_iff hs hq).mp
    by_contra h
    have hlt : 1 + q < sharpC q := by nlinarith [sharpC_gt hq]
    exact (not_lt.mpr (aux_sharp hs hq)) (he.symm ▸ mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero h))
  · intro h
    rw [endpoints_zero hs hq h, (momH_eq_zero_iff hs hq).mpr h]
    ring

omit hs hq in
theorem attain_aux {v : ℝ} (hv : 0 < v) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1) ∧
      0 < momH ν v ∧ momW ν v = sharpC v * momH ν v ^ 2 := by
  obtain ⟨ν,hν,hS,he⟩ := hinge_law (xi_mem hv)
  letI := hν
  have h1 : ∀ t ∈ Ioo (0:ℝ) 1, cdfL ν t = 1 * hinge (xi v) t := by
    intro t ht
    rw [one_mul]; exact he t ht
  refine ⟨ν,hν,hS,?_,(aux_equality hS hv).mpr (Or.inr ⟨1,one_pos,?_,h1⟩)⟩
  · rw [(hinge_moments hS hv h1).1]
    have := (xi_mem hv).1
    positivity
  · linarith [(xi_mem hv).1]

def ValidAt (v C : ℝ) : Prop :=
  ∀ ν : Measure ℝ, IsProbabilityMeasure ν → (∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1) →
    C * momH ν v ^ 2 ≤ momW ν v

omit hs hq in
theorem best_constant {v : ℝ} (hv : 0 < v) :
    IsGreatest {C : ℝ | ValidAt v C} (sharpC v) := by
  constructor
  · intro ν hν hS
    exact aux_sharp hS hv
  · intro C hc
    obtain ⟨ν,hν,hS,hh,hw⟩ := attain_aux hv
    exact le_of_mul_le_mul_right ((hc ν hν hS).trans_eq hw) (pow_pos hh 2)

end Planar
