import Z7PBase
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k : ℕ} {c γ d a u v x y : ℝ}


def energy (a γ x y : ℝ) := (y / x ^ γ)^a⁻¹
def perspective (p t y : ℝ) := t * (y/t)^p

theorem energy_eq (ha : 0 < a) (ha' : a < 1) (hx : 0 < x) (hy : 0 ≤ y) :
    energy a γ x y = perspective a⁻¹ (x^(γ/(1-a))) y := by
  have hs : 0 < 1-a := sub_pos.mpr ha'
  have H : γ*a⁻¹ = γ/(1-a)*a⁻¹-γ/(1-a) := by field_simp;ring
  unfold energy perspective
  rw [Real.div_rpow hy (by positivity),Real.div_rpow hy (by positivity),←Real.rpow_mul hx.le,
    ←Real.rpow_mul hx.le,H,Real.rpow_sub hx]
  rw [div_div_eq_mul_div,mul_div_assoc',mul_comm]
  
theorem perspective_le {p x₁ x₂ y₁ y₂ : ℝ} (hp : 1 ≤ p)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    perspective p (u*x₁+v*x₂) (u*y₁+v*y₂) ≤
      u*perspective p x₁ y₁+v*perspective p x₂ y₂ := by
  let t := u*x₁+v*x₂
  have ht : 0 < t := by
    rcases hu.eq_or_lt with h|h
    · have hv' : 0 < v := by linarith
      unfold t;positivity
    unfold t;positivity
  have he : u*x₁/t+v*x₂/t=1 := by rw [←add_div];exact div_self ht.ne'
  have h := (convexOn_rpow hp).2 (show y₁/x₁ ∈ Ici 0 from div_nonneg hy₁ hx₁.le)
    (show y₂/x₂ ∈ Ici 0 from div_nonneg hy₂ hx₂.le) (by positivity) (by positivity) he
  simp only [smul_eq_mul] at h
  rw [show (u*x₁/t)*(y₁/x₁)+(v*x₂/t)*(y₂/x₂)=(u*y₁+v*y₂)/t by field_simp;ring] at h
  refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
  unfold perspective
  field_simp
  ring

theorem perspective_anti {p x₁ x₂ : ℝ} (hp : 1 ≤ p) (hx₁ : 0 < x₁) (hl : x₁ ≤ x₂)
    (hy : 0 ≤ y) : perspective p x₂ y ≤ perspective p x₁ y := by
  have hx₂ := hx₁.trans_le hl
  have he (x : ℝ) (hx : 0 < x) : perspective p x y = y^p/x^(p-1) := by
    rw [perspective,Real.div_rpow hy hx.le,Real.rpow_sub hx,Real.rpow_one]
    field_simp; ring
  rw [he x₁ hx₁,he x₂ hx₂]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hx₁.le hl (sub_nonneg.mpr hp))

theorem energy_le {x₁ x₂ y₁ y₂ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (h : a+γ ≤ 1)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    energy a γ (u*x₁+v*x₂) (u*y₁+v*y₂) ≤
      u*energy a γ x₁ y₁+v*energy a γ x₂ y₂ := by
  have ha' : a < 1 := by linarith
  have hp : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha'.le
  have ht {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < u*r+v*s := by
    rcases hu.eq_or_lt with h|h
    · have hv' : 0 < v := by linarith
      positivity
    positivity
  have hq := sub_pos.mpr ha'
  rw [energy_eq ha ha' (ht hx₁ hx₂) (by positivity),energy_eq ha ha' hx₁ hy₁,energy_eq ha ha' hx₂ hy₂]
  refine le_trans (perspective_anti hp (ht (by positivity) (by positivity)) ?_ (by positivity))
    (perspective_le hp (by positivity) (by positivity) hy₁ hy₂ hu hv huv)
  let q := γ/(1-a)
  have hq₁ : 0 < q := div_pos hγ hq
  have hq₂ : 1 ≤ q⁻¹ := (one_le_inv₀ hq₁).mpr <| (div_le_one hq).mpr (by linarith)
  have h' := (convexOn_rpow hq₂).2
    (show x₁^q ∈ Ici 0 from (Real.rpow_pos_of_pos hx₁ _).le)
    (show x₂^q ∈ Ici 0 from (Real.rpow_pos_of_pos hx₂ _).le) hu hv huv
  simp only [smul_eq_mul,Real.rpow_rpow_inv hx₁.le hq₁.ne',Real.rpow_rpow_inv hx₂.le hq₁.ne'] at h'
  have hs := Real.rpow_le_rpow (by positivity) h' hq₁.le
  rw [Real.rpow_inv_rpow (by positivity) hq₁.ne'] at hs
  exact hs

end Planar.Z7P
