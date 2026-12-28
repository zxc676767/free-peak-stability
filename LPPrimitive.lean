import LPContinuous
import LPSlopes

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

namespace Curve
variable (P : KL.Face A Y) {x y : ℝ}

theorem before (h : First A Y X) (p : ℝ)
    (hz : x∈Ioo P.l P.r) (hx : x<(X p).1) : p < τ P x := by
  obtain ⟨w,hw,he,hf⟩ := P.att _ (Ioo_subset_Icc_self hz)
  have hj := h.2 p w hw (he.symm ▸ hx)
  obtain ⟨hs,hy,_⟩ := P.peak h.1 p
  rw [he,hf,← hy] at hj
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hx).le
  linarith only [hj,left_slope P hz hs hx]

theorem after (h : First A Y X) (p : ℝ)
    (hz : x∈Ioo P.l P.r) (hx : (X p).1<x) : τ P x ≤ p := by
  obtain ⟨hs,hy,hu⟩ := P.peak h.1 p
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  linarith only [hu _ (Ioo_subset_Icc_self hz),hy,right_slope P hs hz hx]

theorem int : IntegrableOn (τ P) (Ioc P.l P.r) := by
  obtain ⟨W,hW⟩ := first (A:=A) ⟨P.compact,P.convex,P.nonempty⟩ Y
  have h := P.support _ (hW.1 0).1
  have hl : IntegrableOn (τ P) (Ioc P.l (W 0).1) := by
    apply intervalIntegral.integrableOn_deriv_right_of_nonneg
      ((cont P).mono (Icc_subset_Icc_right h.2))
    · exact fun x hx => deriv P ⟨hx.1,hx.2.trans_le h.2⟩
    exact fun x hx => (before P hW 0 ⟨hx.1,hx.2.trans_le h.2⟩ hx.2).le
  have hr : IntegrableOn (-τ P) (Ioc (W 0).1 P.r) := by
    apply intervalIntegral.integrableOn_deriv_right_of_nonneg
      (((cont P).mono (Icc_subset_Icc_left h.1)).neg)
    · exact fun x hx => (deriv P ⟨h.1.trans_lt hx.1,hx.2⟩).neg
    exact fun x hx => neg_nonneg.mpr (after P hW 0 ⟨h.1.trans_lt hx.1,hx.2⟩ hx.1)
  have ht : IntegrableOn (τ P) (Ioc (W 0).1 P.r) := by
    simpa only [neg_neg] using hr.neg
  have hi := hl.union ht
  rwa [Ioc_union_Ioc_eq_Ioc h.1 h.2] at hi

theorem primitive (hx : x∈Icc P.l P.r) :
    (∫ t in Ioo P.l x, τ P t) = P.F x - P.F P.l := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hx.1]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    ((cont P).mono (Icc_subset_Icc_right hx.2))
  · exact fun z hz => deriv P ⟨hz.1,hz.2.trans_le hx.2⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  exact (int P).mono_set (Ioc_subset_Ioc_right hx.2)
end Curve

end Planar.LP
