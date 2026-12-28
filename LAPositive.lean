import LAArea

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

/-- Twice the mixed-area excess in the planar Minkowski inequality. -/
def gap (A B : Set (Space 2)) :=
  2*(KL.Plane.mixed A B-Real.sqrt (volume.real A)*Real.sqrt (volume.real B))

theorem gap_nonneg {A B : Set (Space 2)} (ha : PR.Solid A) (hb : PR.Solid B) :
    0 ≤ gap A B := by
  have hc : IsCompact (mix A B (1/2)) := (ha.compact.smul _).add (hb.compact.smul _)
  have hv : Convex ℝ (mix A B (1/2)) := (ha.convex.smul _).add (hb.convex.smul _)
  have hm := ND.bm (by decide : 0<2) ha.compact hb.compact hc ha.convex hb.convex hv
    ha.pos hb.pos (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1-1/2) (by ring)
    (fun x hx y hy => Set.add_mem_add (Set.smul_mem_smul_set hx) (Set.smul_mem_smul_set hy))
  norm_num [← Real.sqrt_eq_rpow] at hm
  have hh := pow_le_pow_left₀ (by positivity) hm 2
  rw [Real.sq_sqrt measureReal_nonneg,mix,
    KL.Plane.polynomial ha hb (by norm_num) (by norm_num)] at hh
  rw [gap]
  nlinarith only [hh,Real.sq_sqrt (measureReal_nonneg (μ:=volume) (s:=A)),
    Real.sq_sqrt (measureReal_nonneg (μ:=volume) (s:=B))]

theorem gap_compare {A B : Set (Space 2)} (ha : |volume.real A-1|≤d)
    (hb : |volume.real B-1|≤d) : gap A B ≤ defect A B + (2*d)^2 := by
  have aux (x : ℝ) (hx : 0≤x) (h : |x-1|≤d) : |Real.sqrt x-1|≤d := by
    refine le_trans ?_ h
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt x+1 by
      exact le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg (Real.sqrt x-1))
    rw [mul_one,← abs_of_nonneg (show 0≤Real.sqrt x+1 by positivity),
      ← abs_mul,show (Real.sqrt x-1)*(Real.sqrt x+1)=x-1 by nlinarith [Real.sq_sqrt hx]] at hp
    exact hp
  have h₁ := aux _ measureReal_nonneg ha
  have h₂ := aux _ measureReal_nonneg hb
  have ht : |Real.sqrt (volume.real A)-Real.sqrt (volume.real B)|≤2*d := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,
      (abs_le.mp h₁).2,(abs_le.mp h₂).2]
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at he
  rw [gap,defect]
  linarith only [he,Real.sq_sqrt (measureReal_nonneg (μ:=volume) (s:=A)),
    Real.sq_sqrt (measureReal_nonneg (μ:=volume) (s:=B))]

end Planar.LA
