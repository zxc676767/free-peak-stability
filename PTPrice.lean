import PRateCost
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.PT
open Dimension NP NJ LD OD Ref
variable {s c : ℝ} {B L : ℝ → ℝ} {l₀ : JD.Test PI.Z}
  {K : Profile₂} {x : Space 2}

attribute [local instance] LB.unit_prob

theorem price (hs : 0<1+((2:ℕ):ℝ)*s) (hq : LB.QData s B L)
    (hc : c∈Ioo (-1:ℝ) 1) : B (-c)≤L (-c) := by
  have hs' : 0<1+2*s := by simpa using hs
  letI := LB.ν_prob hs'
  obtain ⟨t,_,_,he⟩ := PRate.tilted hs hq hc
  obtain ⟨D,hD⟩ := hq.1
  have hc' : -c∈Icc (-1:ℝ) 1 := ⟨neg_le_neg hc.2.le,by linarith only [hc.1]⟩
  have hm (r : ℝ) : B (-c)-c+(t*c)*(2*r)≤PRate.cost s t r := by
    have h := LB.affine_price hD hc' 1 (t*2*r)
    have hi : Integrable (fun y => 1-t*2*r*LB.Z s y) (LB.ν s) :=
      (integrable_const _).sub ((LB.Z_int hs').const_mul _)
    unfold LB.charge at h
    rw [integral_sub hi.abs (hi.const_mul _),integral_const_mul,
      integral_sub (integrable_const _) ((LB.Z_int hs').const_mul _),
      integral_const_mul,LB.Z_mass hs',integral_const] at h
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
    unfold PRate.cost
    linarith only [h]
  have hi : Integrable (PRate.cost s t) LB.unit :=
    (PRate.cost_continuous hs' t).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := integral_mono ((integrable_const (B (-c)-c)).add
    (LB.twice_int.const_mul (t*c))) hi hm
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (LB.twice_int.const_mul _),integral_const_mul,
    LB.twice_mass,he,integral_const] at hh
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  linarith only [hh]

end Planar.PT