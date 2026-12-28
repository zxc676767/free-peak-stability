import OTMoments
import OTWeight
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OT
open Dimension ND BP Ref CX JS
variable {s u v y x : ℝ} {m n : ℕ}


theorem signed (m : ℕ) (s u v : ℝ) :
    sharpWeight m s u v = fun y => prefactor m s u v*kernel m s u v y := by
  funext y
  rw [sharpWeight,kernel,mul_assoc (Real.exp _ * _),sign_product,mul_assoc (Real.exp _ * _)]

theorem target_normalization (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    target n s^n*FG.J n s 0=1 := by
  rw [target,one_div,Real.rpow_inv_natCast_pow (tilted_exact hs).1.le hn.ne']
  exact ref_mass hs

/-- Exact normalization of the quadratic coefficient over all positive
heights. All three intervals, including the two exterior ones, enter. -/
theorem sharp_integral (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    IntegrableOn (sharpWeight m s u v) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), sharpWeight m s u v y) =
      4*(T s u*T s v/(T s v-T s u))^2 := by
  obtain ⟨hi,he⟩ := kernel_integral hs h
  rw [signed]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,prefactor]
  have ht := target_normalization (by omega : 0<m+2) hs
  have hd := sub_pos.mpr (T_strict s h.hi)
  calc
    _ = 4*(T s u*T s v/(T s v-T s u))^2 *
          (target (m+2) s^(m+2)*FG.J (m+2) s 0) := by
            field_simp
            ring
    _ = _ := by rw [ht,mul_one]

theorem rate_integral (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    (∫ y in Ioi (0:ℝ), OP.conversion (m+2) s u v y *
      (OP.amplitude m s u v * (|(T s y-T s u)*(T s y-T s v)| /T s y))) =
        4*(T s u*T s v/(T s v-T s u))^2 := by
  refine Eq.trans ?_ (sharp_integral hs h).2
  exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => (sharp_as_rate m s u v hy).symm)

end Planar.OT