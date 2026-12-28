import LMAugment
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LM
open Dimension LI
variable {n : ℕ} {r a b x y t : ℝ}

open LJ
variable {A B : Set (E n)}
theorem absorb (ha : IsCompact A) (hb : IsCompact B) (h : base A = base B) (hr : 0≤r) (z : ℝ) :
    (∫ x in base A, |hi A x-hi B x-z|+|lo A x-lo B x+z|) ≤
      (∫ x in base A, |hi A x-(hi B x+r)-z|+|lo A x-lo B x+z|)+volume.real (base A)*r := by
  have ht (t : ℝ) : IntegrableOn (fun _ : Z n => t) (base A) :=
    integrableOn_const.mpr (Or.inr (base_compact ha).measure_lt_top)
  have hu := intHi hb
  have hl := intLo hb
  rw [← h] at hu hl
  have hi' : IntegrableOn (fun x => |hi A x-(hi B x+r)-z|+|lo A x-lo B x+z|) (base A) :=
    (((intHi ha).sub (hu.add (ht r))).sub (ht z)).abs.add
      (((intLo ha).sub hl).add (ht z)).abs
  have hc : (∫ _ in base A, r) = volume.real (base A)*r := by rw [setIntegral_const,smul_eq_mul]
  rw [← hc,← integral_add hi' (ht r)]
  refine setIntegral_mono_on (shift_integrable ha hb h z) (hi'.add (ht r))
    (base_compact ha).measurableSet ?_
  intro x _
  have hx := abs_add_le (hi A x-(hi B x+r)-z) r
  rw [abs_of_nonneg hr,show hi A x-(hi B x+r)-z+r = hi A x-hi B x-z by ring] at hx
  linarith only [hx]

end Planar.LM
