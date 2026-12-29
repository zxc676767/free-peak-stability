import Z7NShape
import Z7DFirst

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
open Z7P QP
variable {c D : ℝ}

/-- Check the actual second moment of the explicit endpoint limit.
Weak convergence alone would not imply conservation of variance. -/
theorem normalized_limit (h : Z7P.Good c D) :
    let u := Real.sqrt (residual c D)*(1/Real.sqrt (c^2))
    let v := gam c/D*(1/Real.sqrt (c^2))
    let A := v^3 * skewFirst (1-c)
    0 < A ∧ QP.Moments (limitLaw c u v) (fun x => x) 1 A := by
  intro u v
  let a := skewFirst (1-c)
  have ha : 0 < a := skewFirst_pos ⟨sub_pos.mpr h.hc.2,sub_lt_self _ h.hc.1⟩
  obtain ⟨p,hp⟩ := first_moments_exact h.hc
  have hm : Moments CX.noise (core c) p a := hp
  have he : sigma c = p := hm.variance
  have hc := h.hc.1
  have hd := h.D_pos
  have hg := h.hγ
  have hv : 0 < v := by unfold v; positivity
  have hvu : v^2*p+u^2*1 = 1 := by
    unfold v u
    rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (residual_pos h).le,
      div_pow (1:ℝ),Real.sq_sqrt (sq_nonneg _),residual,he]
    field_simp
    ring
  have hx : Moments (limitLaw c u v) (fun x => x) (v^2*p+u^2*1) (v^3*a+u^3*0) :=
    QE.push_moments ((QE.scale_moments hm v).prod (QE.scale_moments QE.normal_moments u))
  rw [hvu,mul_zero,add_zero] at hx
  exact ⟨mul_pos (pow_pos hv _) ha,hx⟩

end Planar.Z7N
