import LLBase
import LKOverlap

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

theorem mid_lower (ha : IsCompact A) (ca : Convex ℝ A) (hb : IsCompact B)
    (cb : Convex ℝ B) (h : LI.base A = LI.base B) :
    (volume.real A+volume.real B)/2 ≤ volume.real (LI.middle A B) := by
  have hm := LI.middle_compact ha hb
  have cm := LI.middle_convex ca cb
  have hm' : IntegrableOn (fun x => LI.hi (LI.middle A B) x+LI.lo (LI.middle A B) x) (LI.base (LI.middle A B)) := (LI.intHi hm).add (LI.intLo hm)
  rw [LI.middle_base ca h] at hm'
  have hb' : IntegrableOn (fun x => LI.hi B x+LI.lo B x) (LI.base B) := (LI.intHi hb).add (LI.intLo hb)
  rw [← h] at hb'
  have ha' : IntegrableOn (fun x => LI.hi A x+LI.lo A x) (LI.base A) := (LI.intHi ha).add (LI.intLo ha)
  have he : (volume.real A+volume.real B)/2 =
      ∫ x in LI.base A, (1/2:ℝ)*((LI.hi A x+LI.lo A x)+(LI.hi B x+LI.lo B x)) := by
    rw [integral_const_mul,integral_add ha' hb',LI.area ha ca,h,LI.area hb cb]
    ring
  rw [he,← LI.area hm cm,LI.middle_base ca h]
  refine setIntegral_mono_on ((ha'.add hb').const_mul (1/2:ℝ)) hm'
    (LI.base_compact ha).measurableSet ?_
  intro x hx
  have hx₁ := LI.midHi ha ca hb cb h x hx x hx
  have hx₂ := LI.midLo ha ca hb cb h x hx x hx
  have hh : (1/2:ℝ) • x + (1/2:ℝ) • x=x := by
    rw [← add_smul,show (1/2+1/2:ℝ)=1 by norm_num,one_smul]
  rw [hh] at hx₁ hx₂
  linarith only [hx₁,hx₂]

theorem volume_smul (A : Set (LI.E n)) (hr : 0≤r) :
    volume.real (r • A) = r^(n+1)*volume.real A := by
  letI : (volume : Measure (LI.E n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (LI.Z n)) (volume : Measure ℝ)
  have hd : Module.finrank ℝ (LI.E n) = n+1 := by
    simp [LI.E,LI.Z,Space,Module.finrank_prod]
  rw [Measure.real,Measure.real,Measure.addHaar_smul_of_nonneg volume hr A,hd,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]

end Planar.LL
