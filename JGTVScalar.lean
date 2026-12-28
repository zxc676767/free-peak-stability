import JGTVLayer
import VTriangle

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

def weight (n : ℕ) (s c y : ℝ) := Real.exp (-y)*(BP.high s c y)^n
def mass (n : ℕ) (s c : ℝ) := BP.moment n (BP.high s c) 0

theorem weight_int (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) :
    IntegrableOn (weight n s c) (Ioi 0) := by
  simpa only [pow_zero,mul_one,weight] using
    BP.moment_int (high_arc s hc) hs (by norm_num : 0≤2)

theorem weight_mass (n : ℕ) (s c : ℝ) :
    (∫ y in Ioi 0, weight n s c y) = mass n s c := by
  simp only [weight,mass,BP.moment,pow_zero,mul_one]

/-- The L¹ amplitude error for an arbitrary affine volume profile. -/
def amplitude (f : Space n → ℝ) (s c v : ℝ) :=
  ∫ y in Ioi 0, |V.lift f y - v*weight n s c y|

theorem amplitude_int (hf : Law s f) (hs : 0<1+(n:ℝ)*s) (hc : 0≤c) (v : ℝ) :
    IntegrableOn (fun y => |V.lift f y - v*weight n s c y|) (Ioi 0) :=
  ((V.lift_int hf).integrable.sub ((weight_int hs hc).integrable.const_mul v)).abs

theorem amplitude_eq (hf : Law s f) (y : ℝ) (k c v : ℝ) :
    |volume.real (level f y) - (k*(T s y+c))^n*v| * (M f * Real.exp (-y)) =
      |V.lift f y - M f*k^n*v * weight n s c y| := by
  have h := mul_pos hf.M_eq.1 (Real.exp_pos (-y))
  rw [← abs_of_pos h,← abs_mul,V.lift,CX.p,CX.tilt_info hf,weight,BP.high,mul_pow]
  apply congrArg abs
  ring

theorem error_int (hf : Law s f) (hs : 0<1+(n:ℝ)*s)
    (hc : 0≤c) (hb : 0≤b) (v r : ℝ) :
    IntegrableOn (fun y => |V.lift f y - v*weight n s c y| +
      r*(4*weight n s b y + weight n s c y)) (Ioi 0) ∧
    (∫ y in Ioi 0, |V.lift f y - v*weight n s c y| +
      r*(4*weight n s b y + weight n s c y)) =
      amplitude f s c v + r*(4*mass n s b + mass n s c) := by
  have hp := (amplitude_int hf hs hc v).integrable
  have hi : Integrable (fun y => 4*weight n s b y + weight n s c y) (volume.restrict (Ioi 0)) :=
    ((weight_int hs hb).integrable.const_mul 4).add (weight_int hs hc).integrable
  refine ⟨hp.add (hi.const_mul _),?_⟩
  rw [integral_add hp (hi.const_mul _),integral_const_mul,
    integral_add ((weight_int hs hb).integrable.const_mul _) (weight_int hs hc).integrable,
    integral_const_mul,weight_mass,weight_mass]
  rfl

end Planar.JGTV
