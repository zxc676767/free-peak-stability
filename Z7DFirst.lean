import Z7DDefs
import BPLaplace

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k i : ℕ} {c γ d a u v D : ℝ}


def skewFirst (p : ℝ) := 2*p^3*(1-p)/((1+p)^3*(1+2*p)*(1+3*p))

theorem skewFirst_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < skewFirst p := by
  have hp' := hp.1
  have hq := sub_pos.mpr hp.2
  unfold skewFirst
  positivity

private theorem first_skew {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    (∫ e, (1/(1+p) - Real.exp (-p*e))^3 ∂CX.noise) = skewFirst p := by
  let A := 1/(1+p)
  have hp' := hp.1
  have h₂ : -(2*p) < 1 := by linarith
  have h₃ : -(3*p) < 1 := by linarith
  have h₁ : -p < 1 := by linarith
  have h : (fun e => (1/(1+p) - Real.exp (-p*e))^3) =
      fun e => A^3 - 3*A^2 * Real.exp (-p*e) + 3*A * Real.exp (-(2*p)*e)
        - Real.exp (-(3*p)*e) := by
    funext e
    rw [show -(3*p)*e = (-p*e)+(-(2*p)*e) by ring,
      show -(2*p)*e = (-p*e)+(-p*e) by ring]
    simp only [Real.exp_add]
    unfold A;ring
  have hi₁ := (BP.noise_exp_int h₁).const_mul (3*A^2)
  have hi₂ := (BP.noise_exp_int h₂).const_mul (3*A)
  have hs := (integrable_const (A^3) (μ:=CX.noise)).sub hi₁
  erw [h,integral_sub (hs.add hi₂) (BP.noise_exp_int h₃),integral_add hs hi₂,
    integral_sub (integrable_const _) hi₁,integral_const,measureReal_univ_eq_one,one_smul,
    integral_const_mul,integral_const_mul,BP.noise_exp h₁,BP.noise_exp h₂,BP.noise_exp h₃]
  simp only [sub_neg_eq_add,A]
  unfold skewFirst
  field_simp
  ring

theorem first_moments_exact (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ u : ℝ, QP.Moments CX.noise (fun e => first c e - (∫ x, first c x ∂CX.noise)) u
      (skewFirst (1-c)) := by
  let p := 1-c
  have hp : p ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hc.2,sub_lt_self _ hc.1⟩
  have h₁ : -p < 1 := by linarith [hp.1]
  let X := fun e => first c e - (∫ x, first c x ∂CX.noise)
  have hi : Integrable (first c) CX.noise :=
    (integrable_const _).sub (BP.noise_exp_int h₁)
  have he : (∫ e, first c e ∂CX.noise) = 1 - 1/(1+p) := by
    change (∫ e, 1 - Real.exp (-p*e) ∂CX.noise) = _
    rw [integral_sub (integrable_const _) (BP.noise_exp_int h₁),
      integral_const,measureReal_univ_eq_one,one_smul,BP.noise_exp h₁,sub_neg_eq_add]
  have hX : X = fun e => 1/(1+p)-Real.exp (-p*e) := by
    funext e
    unfold X
    rw [he]
    unfold first p
    ring
  have hid : (∫ e, X e ^ 3 ∂CX.noise) = skewFirst p := by rw [hX];exact first_skew hp
  have h₃ : 0 < ∫ e, X e ^ 3 ∂CX.noise := (skewFirst_pos hp).trans_eq hid.symm
  have h₃' : Integrable (fun e => X e ^ 3) CX.noise := by
    by_contra h
    rw [integral_undef h] at h₃
    exact lt_irrefl _ h₃
  have hx : Measurable X := (first_meas _).sub measurable_const
  have h₂ : Integrable (fun e => X e ^ 2) CX.noise := by
    apply (integrable_const ((1+|∫ x, first c x ∂CX.noise|)^2)).mono'
      (hx.pow_const _).aestronglyMeasurable
    filter_upwards [CX.noise_nonneg] with e he'
    rw [Real.norm_eq_abs,abs_pow]
    have hm := first_mem hc.2 he'
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) _
    rw [abs_of_nonneg hm.1]
    gcongr;exact hm.2.le
  refine ⟨_,⟨hx,hi.sub (integrable_const _),h₂,h₃',?_,rfl,hid⟩⟩
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,
    one_smul,sub_self]

theorem first_moments (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ u t : ℝ, QP.Moments CX.noise (fun e => first c e - (∫ x, first c x ∂CX.noise)) u t ∧
      t ≠ 0 := by
  obtain ⟨u,h⟩ := first_moments_exact hc
  exact ⟨u,_,h,(skewFirst_pos ⟨sub_pos.mpr hc.2,sub_lt_self _ hc.1⟩).ne'⟩

end Planar.Z7P
