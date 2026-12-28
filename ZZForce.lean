import ZZMode
import XTWhole
import XTUnique

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.ZZ
open Ref XT

variable {s B A L : ℝ} {n : ℕ}

private theorem weighted_identity (hn : 0<n) (s A L y : ℝ) :
    Real.exp (-y)*(T s y^(n-1)*(A*T s y+L)) = A*w n s y+L*w (n-1) s y := by
  unfold w
  rw [show T s y^n=T s y^(n-1)*T s y by rw [←pow_succ,Nat.sub_add_cancel hn]]
  ring

theorem force_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (A L : ℝ) :
    IntegrableOn (fun y => Real.exp (-y)*(T s y^(n-1)*(A*T s y+L))) (Ioi (0:ℝ)) := by
  simp_rw [weighted_identity hn]
  exact ((w_int hs).const_mul A).add ((w_int (smaller hs (Nat.sub_le n 1))).const_mul L)

private theorem mean_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hz : (∫ y in Ioi (0:ℝ), Real.exp (-y)*(T s y^(n-1)*(A*T s y+L)))=0) :
    A+L*((1+(n:ℝ)*s)/(n:ℝ))=0 := by
  have hJ : FG.J (n-1) s 0 = (1+(n:ℝ)*s)/(n:ℝ)*FG.J n s 0 := by
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (n:ℝ)≠0),mul_comm (FG.J _ _ _)]
    exact w_step hn hs
  simp_rw [weighted_identity hn] at hz
  rw [integral_add ((w_int hs).const_mul A) ((w_int (smaller hs (Nat.sub_le n 1))).const_mul L),
    integral_const_mul,integral_const_mul,mass,mass,hJ,←mul_assoc,←add_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right (FG.J_pos hs).ne'

private theorem median_eq (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hb : ∀ᵐ y ∂volume, 0<y → |Real.exp (-y)*(T s y^(n-1)*(A*T s y+L))| ≤ XT.profile n s B y) :
    A+L*median n s=0 := by
  let f := fun y => A*w n s y+L*w (n-1) s y
  let g := optimum n s B
  have hf : Continuous f :=
    (continuous_const.mul (w_cont _ _)).add (continuous_const.mul (w_cont _ _))
  have hg : ContinuousOn g (Ioi 0) :=
    continuousOn_const.mul (loss_cont n s (median n s))
  have h : (fun y => max |f y| (g y)) =ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have h₀ := hy hy'
    rw [weighted_identity hn,XT.profile,indicator_of_mem hy'] at h₀
    exact max_eq_right h₀
  have ht := (cut_spec hs).1
  have hh : max |f (cut n s)| (g (cut n s)) = g (cut n s) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioi (hf.abs.continuousOn.sup hg) hg ht
  have h₁ := max_eq_right_iff.mp hh
  rw [show g (cut n s)=0 by simp [g,optimum,loss,median]] at h₁
  have h₂ := abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))
  have he : (A+L*median n s)*w n s (cut n s)=0 := by
    rw [←h₂]
    unfold f median
    rw [←w_inv hn s ht]
    ring
  exact (mul_eq_zero.mp he).resolve_right (w_pos _ _ ht).ne'

/-- A signed affine loss with zero total mass and dominated by the sharp
    median profile must vanish in both coefficients. -/
theorem force (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hz : (∫ y in Ioi (0:ℝ), Real.exp (-y)*(T s y^(n-1)*(A*T s y+L)))=0)
    (hb : ∀ᵐ y ∂volume, 0<y → |Real.exp (-y)*(T s y^(n-1)*(A*T s y+L))| ≤ XT.profile n s B y) :
    A=0 ∧ L=0 := by
  have h₁ := mean_eq hn hs hz
  have h₂ := median_eq hn hs hb
  have h₃ : L*((1+(n:ℝ)*s)/(n:ℝ)-median n s)=0 := by
    rw [mul_sub]
    linarith only [h₁,h₂]
  have hL := (mul_eq_zero.mp h₃).resolve_right (sub_pos.mpr (mode hn hs)).ne'
  exact ⟨by simpa only [hL,zero_mul,add_zero] using h₂,hL⟩

end Planar.ZZ


