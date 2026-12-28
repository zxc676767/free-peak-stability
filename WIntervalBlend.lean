import Minus87

/-! Interpolation in radius coordinates. Both prescribed moments are affine
in the mixing parameter. On their common level set W is a quadratic. -/

noncomputable section
open MeasureTheory Set
namespace Planar.WInterval

def blend (D E : ℝ → ℝ) (u t : ℝ) := D t - u*(D t-E t)

variable {q r H a b c p u : ℝ} {D E z w : ℝ → ℝ}

theorem blend_eq (D E : ℝ → ℝ) (u t : ℝ) :
    blend D E u t = (1-u)*D t + u*E t := by unfold blend; ring

theorem blend_zero (D E : ℝ → ℝ) : blend D E 0 = D := by ext; simp [blend]
theorem blend_one (D E : ℝ → ℝ) : blend D E 1 = E := by ext; simp [blend]

theorem blend_radius (hd : Radius D) (he : Radius E) (hu : u ∈ Icc (0:ℝ) 1) :
    Radius (blend D E u) := by
  have h0 := sub_nonneg.mpr hu.2
  refine ⟨⟨convex_Icc _ _,?_⟩,?_,?_,?_⟩
  · intro x hx y hy v w hv hw hsum
    have h₁ := hd.concave.2 hx hy hv hw hsum
    have h₂ := he.concave.2 hx hy hv hw hsum
    simp only [smul_eq_mul,blend_eq] at *
    linarith only [mul_le_mul_of_nonneg_left h₁ h0,mul_le_mul_of_nonneg_left h₂ hu.1]
  · simp [blend,hd.initial,he.initial]
  · rw [blend_eq]
    exact add_nonneg (mul_nonneg h0 hd.terminal) (mul_nonneg hu.1 he.terminal)
  · intro t ht
    rw [blend_eq]
    linarith only [mul_le_mul_of_nonneg_left (hd.upper t ht) h0,
      mul_le_mul_of_nonneg_left (he.upper t ht) hu.1]

theorem blend_antitone (hd : Antitone D) (he : Antitone E) (hu : u ∈ Icc (0:ℝ) 1) :
    Antitone (blend D E u) := by
  intro x y hxy
  rw [blend_eq,blend_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd hxy) (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (he hxy) hu.1)

theorem blend_z (hd : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, E t = 1-t*w t) (u : ℝ) :
    ∀ t ∈ Ioo (0:ℝ) 1, blend D E u t = 1-t*blend z w u t := by
  intro t ht
  rw [blend,blend,hd t ht,he t ht]
  ring

theorem rho_sub (hq : 0 < q) (hz : Nice z) (hw : Nice w) :
    rho q (fun t => z t - w t) = rho q z - rho q w := by
  simp only [rho,mul_sub]
  exact integral_sub (hz.ir hq) (hw.ir hq)

theorem rho_blend (hq : 0 < q) (hz : Nice z) (hw : Nice w) (u : ℝ) :
    rho q (blend z w u) = rho q z - u*(rho q z - rho q w) := by
  exact (rho_sub hq hz ((nice_const u).mul (hz.sub hw))).trans
    (by rw [rho_mul,rho_sub hq hz hw])

theorem mStar_blend (hd : Radius D) (he : Radius E) (hq : 0 < q) (u : ℝ) :
    mStar (blend D E u) q = mStar D q - u*(mStar D q - mStar E q) := by
  obtain ⟨μ,hμ,_,hD⟩ := hd.law
  obtain ⟨ν,hν,_,hE⟩ := he.law
  have hm : Nice (blend (cdfL μ) (cdfL ν) u) :=
    (nice_cdfL μ).sub ((nice_const u).mul ((nice_cdfL μ).sub (nice_cdfL ν)))
  rw [mStar_via_rho hm (blend_z hD hE u) hq,
    mStar_via_rho (nice_cdfL μ) hD hq,mStar_via_rho (nice_cdfL ν) hE hq,
    rho_blend hq (nice_cdfL μ) (nice_cdfL ν)]
  ring

theorem blend_prescribed (hd : Radius D) (he : Radius E)
    (hD : Prescribed D q r H) (hE : Prescribed E q r H) (hq : 0 < q) (u : ℝ) :
    Prescribed (blend D E u) q r H := by
  obtain ⟨h0,h1⟩ := hD.matching hE
  unfold Prescribed radiusH
  rw [mStar_blend hd he hq,mStar_blend hd he (show 0 < q+1 by linarith),← h0,← h1,
    sub_self,sub_self,mul_zero,sub_zero,sub_zero]
  exact hD

theorem W_quadratic (hd : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1-t*z t)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, E t = 1-t*w t) (hz : Nice z) (hw : Nice w)
    (h0 : rho q z = rho q w) (hq : 0 < q) (u : ℝ) :
    radiusW (blend D E u) q = radiusW D q +
      u * (-2*piM q (fun t => (z t-w t)*z t)) +
      u^2*piM q (fun t => (z t-w t)^2) := by
  rw [radiusW_eq_auxW q (blend_z hd he u),radiusW_eq_auxW q hd,auxW,auxW,
    rho_blend hq hz hw u,← h0,sub_self,mul_zero,sub_zero]
  unfold blend
  rw [pi_sq_sub hq hz (hz.sub hw)]
  ring

end Planar.WInterval
