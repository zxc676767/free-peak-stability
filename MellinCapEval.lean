import MellinCapShape
import MellinCapTail

/-! The subtraction at zero is performed before integrating. The tail on
(1,∞) and the value of the jump are retained in the finite formula. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MellinCap

def correction (p t : ℝ) := t^(p-1)*(phi t - phi 0)
def ordinary (p t : ℝ) := t^(p-1)*phi t

variable {p : ℝ}

theorem power_unit (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => t^p) (Ioc 0 1) ∧
      (∫ t in Ioc (0:ℝ) 1, t^p) = 1/(p+1) := by
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' hp).1,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hp),
    Real.one_rpow,Real.zero_rpow (by linarith : p+1 ≠ 0),sub_zero]

theorem correction_unit (hp : -1 < p) :
    IntegrableOn (correction p) (Ioc 0 1) ∧
      (∫ t in Ioc (0:ℝ) 1, correction p t) =
        -27/4*(1/(p+1))+9/2*(1/(p+2))-1/(p+3) := by
  let F := fun t : ℝ => -27/4*t^p + 9/2*t^(p+1) - t^(p+2)
  have he : EqOn (correction p) F (Ioc 0 1) := by
    intro t ht
    unfold correction F
    rw [phi_on ⟨ht.1.le,ht.2⟩,phi_zero,show p+2 = p+1+1 by ring,
      Real.rpow_add_one ht.1.ne' (p+1),Real.rpow_add_one ht.1.ne' p,Real.rpow_sub_one ht.1.ne']
    have := ht.1.ne'
    field_simp
    ring
  obtain ⟨hi,ea⟩ := power_unit hp
  obtain ⟨hj,eb⟩ := power_unit (by linarith : -1 < p+1)
  obtain ⟨hk,ec⟩ := power_unit (by linarith : -1 < p+2)
  have hF : IntegrableOn F (Ioc 0 1) :=
    ((hi.const_mul _).add (hj.const_mul _)).sub hk
  refine ⟨hF.congr_fun he.symm measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he]
  unfold F
  have hadd : IntegrableOn (fun t : ℝ => -27/4*t^p + 9/2*t^(p+1)) (Ioc 0 1) :=
    (hi.const_mul _).add (hj.const_mul _)
  rw [integral_sub hadd hk,
    integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,ea,eb,ec]
  ring

theorem correction_tail (hp : p < 0) :
    IntegrableOn (correction p) (Ioi 1) ∧
      (∫ t in Ioi (1:ℝ), correction p t) = 27/8 * (1/p) := by
  have he : EqOn (correction p) (fun t => (-27/8)*t^(p-1)) (Ioi 1) := by
    intro t ht
    rw [correction,phi_off ht,phi_zero]
    ring
  obtain ⟨hi,ht⟩ := tail_power hp
  refine ⟨IntegrableOn.congr_fun (hi.const_mul _) he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,ht]
  ring

private theorem radial_algebra (hp : -1 < p) (hn : p ≠ 0) :
    p * (-27/4*(1/(p+1))+9/2*(1/(p+2))-1/(p+3)+27/8*(1/p)) =
      Cubic.radial p := by
  have h₁ : 0 < p+1 := by linarith
  have h₂ : 0 < p+2 := by linarith
  have h₃ : 0 < p+3 := by linarith
  rw [Cubic.radial,Cubic.shell_eval hp]
  field_simp
  ring

theorem correction_eval (hp : p ∈ Ioo (-1:ℝ) 0) :
    IntegrableOn (correction p) (Ioi 0) ∧
      p * (∫ t in Ioi (0:ℝ), correction p t) = Cubic.radial p := by
  obtain ⟨hi,he⟩ := correction_unit hp.1
  obtain ⟨hj,hf⟩ := correction_tail hp.2
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ hx h => (show (1:ℝ) < _ from h).not_le hx.2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union hd measurableSet_Ioi hi hj,
    he,hf,radial_algebra hp.1 hp.2.ne]
  exact ⟨hi.union hj,rfl⟩

theorem ordinary_eval (hp : 0 < p) :
    IntegrableOn (ordinary p) (Ioi 0) ∧
      p * (∫ t in Ioi (0:ℝ), ordinary p t) = Cubic.radial p := by
  have h : -1 < p := by linarith
  obtain ⟨hi,he⟩ := correction_unit h
  obtain ⟨hj,hf⟩ := power_unit (by linarith : -1 < p-1)
  have e : ordinary p = fun t => correction p t + 27/8 * t^(p-1) := by
    ext t
    rw [ordinary,correction,phi_zero]
    ring
  have hu : IntegrableOn (ordinary p) (Ioc 0 1) := by
    rw [e]
    exact hi.add (hj.const_mul _)
  have hz : EqOn (ordinary p) (fun _ => 0) (Ioi 1) := by
    intro t ht
    rw [ordinary,phi_off ht,mul_zero]
  have hv : IntegrableOn (ordinary p) (Ioi 1) :=
    IntegrableOn.congr_fun (integrable_zero _ _ _) hz.symm measurableSet_Ioi
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ hx hy => (show (1:ℝ) < _ from hy).not_le hx.2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union hd measurableSet_Ioi hu hv,
    setIntegral_congr_fun measurableSet_Ioi hz,integral_zero,add_zero]
  refine ⟨hu.union hv,?_⟩
  rw [e,integral_add hi (hj.const_mul _),he,integral_const_mul,hf,sub_add_cancel]
  exact radial_algebra h hp.ne'

theorem jump (hp : p ∈ Ioo (-1:ℝ) 0) :
    p * (∫ t in Ioi (0:ℝ), t^(p-1)*(phi t-phi 0)) =
      (1/2:ℝ)^3 + 3*(∫ t in (0:ℝ)..1, t^p*(3/2-t)^2) := by
  rw [show (∫ t in Ioi (0:ℝ), t^(p-1)*(phi t-phi 0)) = ∫ t in Ioi (0:ℝ), correction p t
      from rfl,(correction_eval hp).2,Cubic.radial]
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun t : ℝ => (1-t)^p*(t+1/2)^2) 1
  simp only [sub_sub_cancel,sub_self,sub_zero,show ∀ t : ℝ, 1-t+1/2=3/2-t from
    fun _ => by ring] at h
  rw [h]

end Planar.MellinCap
