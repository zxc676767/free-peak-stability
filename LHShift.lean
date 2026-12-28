import LHBound

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

theorem length_le (hB : PR.Solid B) (hP : Body P) : length B P ≤ mixed B P := by
  have h := Real.sqrt_le_sqrt (sub_le_self ((mixed B P)^2)
    (measureReal_nonneg (μ:=volume) (s:=P)))
  rw [Real.sqrt_sq (mixed_nn (body hB) hP)] at h
  exact h

theorem projection (hB : PR.Solid B) (hX : PR.Solid X)
    (hY : PR.Solid Y) (hP : Body P) (hb : volume.real B=1)
    (hd : 0≤d) (hD : t^2*LA.defect X Y≤d^2)
    (he : |t*(mixed X B-mixed Y B)|≤e) :
    |t*(mixed X P-mixed Y P)| ≤ d*length B P+2*e*mixed B P := by
  have h₁ := four_scaled hX hB hY hP hb t hd hD
  have hp := mixed_nn (body hB) hP
  have h₂ := mul_le_mul he (length_le hB hP) (Real.sqrt_nonneg _)
    ((abs_nonneg _).trans he)
  have h₃ : |t*(mixed X B-mixed Y B)*mixed B P| ≤ e*mixed B P := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right he hp
  unfold length at h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,h₂,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem root_projection (hU : PR.Solid U) (hB : PR.Solid B) (hP : Body P)
    (hu : volume.real U=1) (hb : volume.real B=1)
    (he : 0≤e) (h : mixed U B ∈ Icc 1 (1+e)) :
    deviation U B P ≤ Real.sqrt (2*e)*length B P+2*e*mixed B P := by
  have hd : (1:ℝ)^2*LA.defect U B≤(Real.sqrt (2*e))^2 := by
    rw [LA.defect,hu,hb,Real.sq_sqrt (by positivity)]
    linarith only [h.2]
  have hl : |1*(mixed U B-mixed B B)|≤e := by
    rw [one_mul,diag hB,hb,abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith only [h.2]
  simpa only [one_mul,deviation] using projection hB hU hB hP hb (Real.sqrt_nonneg _) hd hl

end Planar.LH
