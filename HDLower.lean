import HDGamma

/-! Lower boundary, s = 0. Moments of the lifted law are obtained
by splitting the integral at the cutoff, with the plateau included. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.HD
open BP
variable {a : ℝ} {n : ℕ}

theorem lower_split (n k : ℕ) (ha : 0 ≤ a) :
    moment n (BP.low 0 a) k = G (n+k) a + a^n * H k a := by
  let f := fun t => Real.exp (-t) * (BP.low 0 a t)^n * t^k
  have hl : ∀ x ∈ Ioc 0 a, f x = w (n+k) x := by
    intro x hx
    simp [f,BP.low,Ref.T,min_eq_left hx.2,w,pow_add,mul_assoc]
  have hr : ∀ x ∈ Ioi a, f x = a^n * w k x := by
    intro x hx
    simp [f,BP.low,Ref.T,min_eq_right ((show a < x from hx).le),w,mul_comm,mul_left_comm,mul_assoc]
  have hi : IntegrableOn f (Ioc 0 a) := (w_int_G (n+k) a).congr_fun
    (fun x hx => (hl x hx).symm) measurableSet_Ioc
  have hj : IntegrableOn f (Ioi a) := ((w_int_H k ha).const_mul (a^n)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hr x hx).symm)
  change (∫ x in Ioi (0:ℝ), f x) = _
  rw [← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj,
    setIntegral_congr_fun measurableSet_Ioc hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_const_mul]
  rfl

theorem H_one (ha : 0 ≤ a) : H 1 a = (a+1)*Real.exp (-a) := by
  rw [show (1:ℕ) = 0+1 from rfl,H_succ 0 ha,H_zero]
  simp [w]; ring

theorem H_two (ha : 0 ≤ a) : H 2 a = (a^2+2*a+2)*Real.exp (-a) := by
  rw [show (2:ℕ) = 1+1 from rfl,H_succ 1 ha,H_one ha]
  norm_num [w]; ring

theorem lower_lift_zero (n : ℕ) (ha : 0 ≤ a) :
    moment (n+1) (BP.low 0 a) 0 = ((n:ℝ)+1) * G n a := by
  rw [lower_split _ _ ha,Nat.add_zero,G_succ _ ha,H_zero,w]
  ring

theorem lower_lift_one (n : ℕ) (ha : 0 ≤ a) :
    moment (n+1) (BP.low 0 a) 1 = ((n:ℝ)+1) * (G (n+1) a + G n a) := by
  rw [lower_split _ _ ha,G_succ (n+1) ha,H_one ha,G_succ n ha]
  simp only [w,Nat.cast_succ,pow_succ]
  ring

theorem lower_lift_two (n : ℕ) (ha : 0 ≤ a) :
    moment (n+1) (BP.low 0 a) 2 = ((n:ℝ)+1) * (G (n+2) a + 2*G (n+1) a + 2*G n a) := by
  rw [lower_split _ _ ha,G_succ (n+2) ha,H_two ha,G_succ (n+1) ha,G_succ n ha]
  simp only [w,Nat.cast_succ,pow_succ]
  ring

theorem lower_law (n : ℕ) (ha : 0 < a) :
    avg (n+1) (BP.low 0 a) = G (n+1) a / G n a ∧
    var (n+1) (BP.low 0 a) = G (n+2) a / G n a - (G (n+1) a / G n a)^2 := by
  have hp := G_pos n ha
  have hm : avg (n+1) (BP.low 0 a) = G (n+1) a / G n a := by
    rw [avg,lower_lift_one _ ha.le,lower_lift_zero _ ha.le]
    field_simp
    ring
  refine ⟨hm,?_⟩
  rw [var,hm,lower_lift_two _ ha.le,lower_lift_zero _ ha.le]
  field_simp
  ring

end Planar.HD
