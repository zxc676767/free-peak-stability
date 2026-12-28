import Profiles
import Matched
import Threshold

/-! Optimality and both branches of equality for the auxiliary estimate
on concave profiles, expressed without the auxiliary probability law. -/
noncomputable section
open MeasureTheory Set
namespace Planar

def radiusH (D : ℝ → ℝ) (q : ℝ) := mStar D q - mStar D (q+1)
def radiusW (D : ℝ → ℝ) (q : ℝ) := auxW q (fun t => (1-D t)/t)
def bent (x c t : ℝ) := 1 - c * max (t-x) 0

variable {D : ℝ → ℝ} {q x c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem radius_moments (hs : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, D t = 1 - t*cdfL μ t) (hq : 0 < q) :
    radiusH D q = momH μ q ∧ radiusW D q = momW μ q := by
  have hz (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (1-D t)/t = cdfL μ t := by
    rw [he t ht,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']
  constructor
  · rw [radiusH,mStar_eq hs he hq,mStar_eq hs he (show 0 < q+1 by linarith),
      moment_diff hs hq]
  · unfold radiusW auxW
    rw [rho_congr (g := cdfL μ) q hz,
      pi_congr (g := fun t => cdfL μ t ^ 2) q (fun t ht => congrArg (fun y : ℝ => y^2) (hz t ht)),
      layer_W hs hq]

theorem bent_radius (hx : x ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hb : c*(1-x) ≤ 1) :
    Radius (bent x c) := by
  refine ⟨⟨convex_Icc _ _, ?_⟩, ?_, ?_, ?_⟩
  · intro a _ b _ u v hu hv huv
    simp only [smul_eq_mul,bent]
    have hh : max (u*a+v*b-x) 0 ≤ u*max (a-x) 0 + v*max (b-x) 0 := by
      refine max_le ?_ (add_nonneg (mul_nonneg hu (le_max_right _ _))
        (mul_nonneg hv (le_max_right _ _)))
      linarith only [congrArg (fun y : ℝ => y*x) huv,
        mul_le_mul_of_nonneg_left (le_max_left (a-x) 0) hu,
        mul_le_mul_of_nonneg_left (le_max_left (b-x) 0) hv]
    linarith only [huv, mul_le_mul_of_nonneg_left hh hc.le]
  · rw [bent,max_eq_right (by linarith [hx.1] : 0-x ≤ 0),mul_zero,sub_zero]
  · rw [bent,max_eq_left (sub_nonneg.mpr hx.2.le)]
    exact sub_nonneg.mpr hb
  · intro t _
    exact sub_le_self _ (mul_nonneg hc.le (le_max_right _ _))

theorem bent_eq (x c : ℝ) {t : ℝ} (ht : 0 < t) :
    bent x c t = 1 - t * (c * hinge x t) := by
  have e : t * hinge x t = max (t-x) 0 := by
    rw [hinge, mul_max_of_nonneg _ _ ht.le, mul_sub, mul_one,
      mul_div_cancel₀ _ ht.ne',mul_zero]
  rw [bent,← e]
  ring

theorem Radius.aux (hd : Radius D) (hq : 0 < q) :
    sharpC q * radiusH D q ^ 2 ≤ radiusW D q := by
  obtain ⟨μ,hμ,hs,he⟩ := hd.law
  obtain ⟨h,w⟩ := radius_moments hs he hq
  rw [h,w]
  exact aux_sharp hs hq

theorem Radius.equality (hd : Radius D) (hq : 0 < q) :
    radiusW D q = sharpC q * radiusH D q ^ 2 ↔
      (∀ t ∈ Ioo (0:ℝ) 1, D t = 1-(1-mStar D q)*t) ∨
      (∃ c : ℝ, 0 < c ∧ c*(1-xi q) ≤ 1 ∧
        ∀ t ∈ Ioo (0:ℝ) 1, D t = bent (xi q) c t) := by
  obtain ⟨μ,hμ,hs,he⟩ := hd.law
  obtain ⟨h,w⟩ := radius_moments hs he hq
  rw [h,w,aux_equality hs hq,endpoints_iff_const hs hq,mStar_eq hs he hq]
  have hi (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (y : ℝ) :
      cdfL μ t = y ↔ D t = 1-t*y := by
    rw [he t ht, sub_right_inj, mul_right_inj' ht.1.ne']
  constructor
  · rintro (ha | ⟨c,hc,hb,hz⟩)
    · exact Or.inl (fun t ht => by rw [mul_comm _ t]; exact (hi t ht _).mp (ha t ht))
    · exact Or.inr ⟨c,hc,hb,fun t ht => by
        rw [bent_eq _ _ ht.1]; exact (hi t ht _).mp (hz t ht)⟩
  · rintro (ha | ⟨c,hc,hb,hz⟩)
    · exact Or.inl (fun t ht => (hi t ht _).mpr (by rw [ha t ht, mul_comm _ t]))
    · exact Or.inr ⟨c,hc,hb,fun t ht => (hi t ht _).mpr (by
        rw [hz t ht, bent_eq _ _ ht.1])⟩

theorem bent_attains (hq : 0 < q) (hc : 0 < c) (hb : c*(1-xi q) ≤ 1) :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Profile (bent (xi q) c) ν) ∧
    0 < radiusH (bent (xi q) c) q ∧
    radiusW (bent (xi q) c) q = sharpC q * radiusH (bent (xi q) c) q ^ 2 := by
  obtain ⟨μ,hμ,hs,he⟩ := scaled_hinge_law (xi_mem hq) hc hb
  have e : ∀ t ∈ Ioo (0:ℝ) 1, bent (xi q) c t = 1-t*cdfL μ t := by
    intro t ht
    rw [bent_eq _ _ ht.1,cdfL,he t ht]
  have hd := bent_radius (xi_mem hq) hc hb
  refine ⟨hd.realize, ?_, (hd.equality hq).mpr (Or.inr ⟨c,hc,hb,fun _ _ => rfl⟩)⟩
  rw [(radius_moments hs e hq).1,(hinge_moments hs hq (c := c) he).1]
  have := (xi_mem hq).1
  positivity

theorem profile_best_constant (hq : 0 < q) :
    IsGreatest {C : ℝ | ∀ (D : ℝ → ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν →
      Profile D ν → C * radiusH D q ^ 2 ≤ radiusW D q} (sharpC q) := by
  constructor
  · intro D ν hν h
    exact h.toRadius.aux hq
  · intro C hC
    obtain ⟨⟨ν,hν,hp⟩,hH,hW⟩ := bent_attains hq one_pos (by linarith [(xi_mem hq).1])
    exact le_of_mul_le_mul_right ((hC _ ν hν hp).trans_eq hW) (pow_pos hH 2)

end Planar
