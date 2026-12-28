import CXIdentify
/-! Equality at one nonzero exponent forces the entire reference law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Law.integral_eq (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (he : (∫ x,information f x ∂sampling f) = mu n s)
    {φ : ℝ → ℝ} (hm : Measurable φ) :
    (∫ x,φ (information f x) ∂sampling f) = ∫ y,φ (W n s y) ∂cube n := by
  rw [← integral_map (info_meas h).aemeasurable hm.aestronglyMeasurable,
    (h.mean_iff_map hn hs).mp he, integral_map (W_measurable _ _).aemeasurable
    hm.aestronglyMeasurable]

theorem Law.exp_eq_iff (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    (∫ x,Real.exp (α*(information f x - ∫ y,information f y ∂sampling f)) ∂sampling f) =
      Real.exp (-α*mu n s) * (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α)) ↔
    α = 0 ∨ (∫ x,information f x ∂sampling f) = mu n s := by
  constructor
  · intro he
    exact or_iff_not_imp_left.mpr fun ha' => le_antisymm (h.moments hn hs).2.2
      (not_lt.mp fun hd => (h.exp_strict hn hs ha ha' hd).ne he)
  · rintro (rfl|he)
    · letI := h.sampling_prob
      rw [← Ref.all_centered hs ha]
      simp
    rw [he,← Ref.all_centered hs ha]
    exact h.integral_eq hn hs he (show Measurable (fun t => Real.exp (α*(t-mu n s)))
      by fun_prop)

theorem Law.var_sharp (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    let m := ∫ x, information f x ∂sampling f
    let v := ∫ x, (information f x-m)^2 ∂sampling f
    v ≤ Ref.sigma2 n s ∧ (v = Ref.sigma2 n s ↔ m = mu n s) := by
  rcases (h.moments hn hs).2.2.eq_or_lt with he|he
  · dsimp only
    rw [he]
    have hv := (h.integral_eq hn hs he
      (show Measurable (fun t => (t-mu n s)^2) by fun_prop)).trans (Ref.W_variance hs)
    exact ⟨hv.le,iff_of_true hv rfl⟩
  · obtain ⟨ha,hb,hc⟩ := h.variance hn hs _ (sub_pos.mpr he) (by ring)
    have hv := sub_pos.mp ((ha.trans_le hb).trans_le hc)
    exact ⟨hv.le,iff_of_false hv.ne he.ne⟩

theorem Law.exp_levels (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) (ha' : α ≠ 0) :
    (∫ x,Real.exp (α*(information f x - ∫ y,information f y ∂sampling f)) ∂sampling f) =
      Real.exp (-α*mu n s) * (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α)) ↔
    ∀ y > 0, M f * volume.real (level f y) = Ref.normC n s * Ref.T s y ^ n := by
  rw [h.exp_eq_iff hn hs ha,or_iff_right ha',h.mean_levels hn hs]

end Planar.ND
