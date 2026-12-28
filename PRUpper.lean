import PRFamily
import BLOrder

/-! Upper extremizers at fixed mean. The levels of the density itself
are classified. The converse uses the unit mass to fix the volume
normalization independent of the choice of body. -/
noncomputable section
open MeasureTheory Set
namespace Planar.PR
open Dimension ND Ref CX BL
variable {n : ℕ} {s c : ℝ} {f u : Space n → ℝ} {F : ℝ → ℝ}

theorem vol_model (H : Set (Space n)) (z : Space n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((fun x => z + r • x) '' H) = r^n * volume.real H := by
  have he : (fun x => z + r • x) '' H =
      (fun x => z + x) '' dilate H 0 r := by
    simp only [dilate,image_image,hom,smul_zero,add_zero]
  rw [he,vol_translate]
  exact area_dilate H 0 hr

theorem Model.profile (hf : Law s f) (hF : ∀ t > 0, 0 ≤ F t)
    (h : Model (level f) (Ioi 0) F) : ProfileOf f F := by
  letI := hf.sampling_prob
  obtain ⟨z,H,hH,_,he⟩ := h
  let k := (M f * volume.real H)⁻¹
  have hk : 0 < k := inv_pos.mpr (mul_pos hf.M_eq.1 hH.pos)
  have ht (t : ℝ) (hp : 0 < t) :
      tilt (sampling f) (information f) t = F t ^ n / k := by
    rw [tilt_info hf,he t hp,vol_model H z (hF t hp),show k = (M f * volume.real H)⁻¹ from rfl,div_inv_eq_mul]
    ring
  have hh := profile_moment (info_nn hf) ht 0
  simp only [pow_zero,mul_one,p_mass _ (info_meas hf)] at hh
  have hm : BP.moment n F 0 = k := by
    simpa only [one_mul] using (div_eq_iff hk.ne').mp hh.symm
  intro t hp
  rw [hm,← ht t hp,tilt_info hf]

theorem upper_profile_iff (hf : Law s f) (hn : 0 < n) (hc : 0 ≤ c) :
    ProfileOf f (BP.high s c) ↔ Model (level f) (Ioi 0) (BP.high s c) := by
  have hp (t : ℝ) (ht : 0 < t) : 0 < BP.high s c t := add_pos_of_pos_of_nonneg (T_pos s ht) hc
  refine ⟨fun h => ?_,Model.profile hf (fun t ht => (hp t ht).le)⟩
  have ha : AffineRange s c f (Ioi 0) := by
    refine ⟨hf,ordConnected_Ioi,fun _ ht => ht,hp,
      ⟨(BP.moment n (BP.high s c) 0)⁻¹ * (M f)⁻¹,?_⟩⟩
    intro t ht
    apply mul_left_cancel₀ hf.M_eq.1.ne'
    rw [h t ht,div_eq_mul_inv]
    conv_rhs => rw [← mul_assoc (BP.high s c t ^ n),← mul_assoc,mul_comm (M f),mul_assoc,
      mul_inv_cancel₀ hf.M_eq.1.ne',mul_one]
  exact ha.model hn (nonempty_Ioi)

theorem upper_equality_iff (hf : Law s f) (hu : Law s u) (hn : 0 < n)
    (hs : 0 < 1+(n:ℝ)*s) (hc : 0 < c) (hu' : ProfileOf u (BP.high s c))
    (he : mean f = mean u) :
    variance f = variance u ↔ Model (level f) (Ioi 0) (BP.high s c) :=
  (BL.upper hf hu hn hs hc hu' he).eq.trans (upper_profile_iff hf hn hc.le)

end Planar.PR
