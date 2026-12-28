import CXBalance

/-! Changes of sign and the order of the two means. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.CX

variable {D : ℝ → ℝ} {a b u c : ℝ}

theorem ae_ne_real (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  apply ae_iff.mpr
  simp

theorem mean_le_of_ratio {p q : ℝ → ℝ}
    (hp : Integrable p) (hq : Integrable q)
    (h1 : Integrable (fun t => p t*t)) (h2 : Integrable (fun t => q t*t))
    (he : (∫ t, p t) = ∫ t, q t)
    (hz : ∀ t < 0, p t = q t)
    (hr : ∀ x y : ℝ, 0 < x → x < y → p x < q x → p y ≤ q y) :
    (∫ t, p t*t) ≤ ∫ t, q t*t := by
  let S := {x : ℝ | 0 < x ∧ p x < q x}
  have hb : BddBelow S := ⟨0,fun _ ht => ht.1.le⟩
  by_cases hn : S.Nonempty
  · let c := sInf S
    have h : ∀ᵐ t : ℝ, p t*t - p t*c ≤ q t*t - q t*c := by
      filter_upwards [ae_ne_real 0] with t ht
      rcases lt_or_gt_of_ne ht with ht'|ht'
      · rw [hz t ht']
      rw [← mul_sub, ← mul_sub]
      rcases lt_trichotomy t c with hlt|rfl|hgt
      · exact mul_le_mul_of_nonpos_right
          (le_of_not_gt (fun h => not_le_of_gt hlt (csInf_le hb ⟨ht',h⟩)))
          (sub_nonpos.mpr hlt.le)
      · simp
      · obtain ⟨x,hx,hxt⟩ := exists_lt_of_csInf_lt hn hgt
        exact mul_le_mul_of_nonneg_right (hr x t hx.1 hxt hx.2) (sub_nonneg.mpr hgt.le)
    have h' := integral_mono_ae (h1.sub (hp.mul_const c)) (h2.sub (hq.mul_const c)) h
    simp only [Pi.sub_apply] at h'
    rw [integral_sub h1 (hp.mul_const _),integral_sub h2 (hq.mul_const _),
      integral_mul_const,integral_mul_const,he] at h'
    linarith only [h']
  · have h : 0 ≤ᵐ[volume] (fun t : ℝ => p t - q t) := by
      filter_upwards [ae_ne_real 0] with t ht
      apply sub_nonneg.mpr
      rcases lt_or_gt_of_ne ht with ht'|ht'
      · exact (hz t ht').ge
      · exact le_of_not_gt (fun h => hn ⟨t,ht',h⟩)
    have he' : (fun t : ℝ => p t - q t) =ᵐ[volume] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae h (hp.sub hq)).mp
      rw [integral_sub hp hq,he,sub_self]
    apply integral_mono_ae h1 h2
    filter_upwards [he'] with t ht
    rw [sub_eq_zero.mp ht]

theorem Balanced.one_crossing (h : Balanced D)
    (hl : ∀ t < a, 0 ≤ D t) (hr : ∀ t > a, D t ≤ 0) : D =ᵐ[volume] 0 := by
  have hn : 0 ≤ (fun t => D t * (a-t)) := by
    intro t
    rcases lt_trichotomy t a with ht|rfl|ht
    · exact mul_nonneg (hl t ht) (sub_nonneg.mpr ht.le)
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (hr t ht) (sub_nonpos.mpr ht.le)
  have hi : Integrable (fun t => D t * (a-t)) := by
    simp_rw [mul_sub]
    exact (h.int.mul_const a).sub h.mom
  have he : (fun t => D t * (a-t)) =ᵐ[volume] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hn hi).mp
    simp_rw [mul_sub]
    rw [integral_sub (h.int.mul_const _) h.mom,integral_mul_const,h.mass,h.mean]
    ring
  filter_upwards [he,ae_ne_real a] with t ht ht'
  exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr (Ne.symm ht'))

end Planar.CX

