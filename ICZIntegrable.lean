import ICZClock
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ICZ
open Ref XT YH
variable {n : ℕ} {s c d y z : ℝ}


/-- The two powers of the radial coordinate come from the mass
and the first moment of the reciprocal clock. -/
theorem radial_weight (hn : 1<n) {ξ : ℝ} (hx : 0<ξ) (s : ℝ) (hy : 0<y) :
    (n:ℝ)*ξ^(n-1)*w n s y * invRad n (ξ*T s y) =
      ((n:ℝ)-1)*ξ^(n-2)*w (n-1) s y := by
  have hp := T_pos s hy
  have hp' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  rw [←w_inv (by omega) s hy,invRad,show n-1=n-2+1 by omega,pow_succ]
  field_simp
  ring

theorem invRad_pos (hn : 1<n) {ξ : ℝ} (hx : 0<ξ) : 0 < invRad n ξ :=
  div_pos (div_pos (sub_pos.mpr (by exact_mod_cast hn)) (by positivity)) hx

theorem radial_prod_int (hs : 0<1+(n:ℝ)*s) (a : ℝ) (k : ℕ) :
    Integrable (fun p : ℝ × ℝ => a*p.1^k*w n s p.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have h : IntegrableOn (fun x : ℝ => a*x^k) (Ioc 0 1) :=
    (show Continuous (fun x : ℝ => a*x^k) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact h.mul_prod (w_int hs)

theorem kernel_integrable (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {φ : ℝ → ℝ}
    (hm : Measurable φ) {a b : ℝ} (hb : ∀ x>0, |φ x| ≤ a + b*x) :
    Integrable (Function.uncurry (kernel n s φ))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have h₁ := (radial_prod_int hs n (n-1)).mul_const a
  have h₂ := (radial_prod_int (smaller hs (Nat.sub_le n 1)) ((n:ℝ)-1) (n-2)).mul_const b
  have hm' : Measurable (Function.uncurry (kernel n s φ)) := by
    have hw := (w_cont n s).measurable
    have ht := (T_continuous s).measurable
    unfold Function.uncurry kernel invRad
    fun_prop
  refine (h₁.add h₂).mono' hm'.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have hx : 0<p.1 := hp.1.1
  have hy : 0<p.2 := hp.2
  have hw := w_pos n s hy
  have ht := invRad_pos hn (mul_pos hx (T_pos s hy))
  simp only [Function.uncurry,kernel,Pi.add_apply,Real.norm_eq_abs,←mul_assoc]
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)*p.1^(n-1)*w n s p.2),
    ←radial_weight hn hx s hy]
  exact (mul_le_mul_of_nonneg_left (hb _ ht) (by positivity)).trans_eq (by ring)

theorem radial_mass (hn : 0<n) :
    (∫ ξ in Ioc (0:ℝ) 1, (n:ℝ)*ξ^(n-1))=1 := by
  rw [integral_const_mul,←intervalIntegral.integral_of_le zero_le_one,integral_pow,
    Nat.sub_add_cancel hn,one_pow,zero_pow hn.ne',sub_zero,
    Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  field_simp

end Planar.ICZ
