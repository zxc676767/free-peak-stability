import LHBridge
import LHFour

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}

theorem Above.transfer (hA : PR.Solid A) (hX : PR.Solid X) (hY : PR.Solid Y)
    (ha : Above A X Y r) (h : Summand B P R) :
    residual A X Y P r ≤ R*residual A X Y B r := by
  obtain ⟨C,hC,hm⟩ := h
  have hc := ha C hC
  simp only [residual] at hc ⊢
  have h₁ := hm _ hX
  have h₂ := hm _ hY
  have h₀ := hm _ hA
  linear_combination hc + h₀ - r*h₁ - (1-r)*h₂

theorem Above.cap (hr : r ∈ Icc (0:ℝ) 1)
    (ha : mixed A B ≤ 1+e) (hx : 1-e≤mixed X B) (hy : 1-e≤mixed Y B) :
    residual A X Y B r ≤ 2*e := by
  unfold residual
  linarith only [ha,mul_le_mul_of_nonneg_left hx hr.1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hr.2)]

theorem transfer (hU : PR.Solid U) (hB : PR.Solid B) (hX : PR.Solid X)
    (hY : PR.Solid Y) (hP : Body P) (hb : volume.real B=1)
    (h : Summand B P R) (hR : 0≤R) (he : 0≤e) (hd : 0≤d)
    (hu : mixed U B ∈ Icc 1 (1+e)) (hx : 1-e≤mixed X B) (hy : 1-e≤mixed Y B)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : Above U X Y r) (h₂ : Above B X Y t)
    (hD : (r-t)^2*LA.defect X Y ≤ d^2) :
    |mixed U P - mixed B P| ≤ d*Real.sqrt ((mixed B P)^2-volume.real P)+8*e*R := by
  have hc := diag hB
  rw [hb] at hc
  have h₃ := Above.cap hr hu.2 hx hy
  have h₄ := Above.cap ht (hc.le.trans (le_add_of_nonneg_right he)) hx hy
  have h₅ := (h₁.transfer hU hX hY h).trans (mul_le_mul_of_nonneg_left h₃ hR)
  have h₆ := (h₂.transfer hB hX hY h).trans (mul_le_mul_of_nonneg_left h₄ hR)
  let l := (r-t)*(mixed X B-mixed Y B)
  have hl : |l| ≤ 3*e := by
    have hh := h₁ B (body hB)
    have hh' := h₂ B (body hB)
    unfold residual at hh hh' h₃ h₄
    unfold l
    rw [abs_le]
    constructor <;> linarith only [hh,hh',h₃,h₄,hu.1,hu.2,hc,he]
  have hΔ : |mixed U P-mixed B P-(r-t)*(mixed X P-mixed Y P)| ≤ 2*e*R := by
    have hh := h₁ P hP
    have hh' := h₂ P hP
    unfold residual at hh hh' h₅ h₆
    rw [abs_le]
    constructor <;> linarith only [hh,hh',h₅,h₆]
  have hβ := h.bound hB
  rw [hc,mul_one] at hβ
  have hp := mixed_nn (body hB) hP
  have hq : Real.sqrt ((mixed B P)^2-volume.real P) ≤ R := by
    refine le_trans ?_ hβ
    nth_rw 2 [← Real.sqrt_sq hp]
    exact Real.sqrt_le_sqrt (sub_le_self _ measureReal_nonneg)
  have hj := four_scaled hX hB hY hP hb (r-t) hd hD
  have hj' : |l*mixed B P| ≤ 3*e*R := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul hl hβ hp (by positivity)
  have hw := mul_le_mul hl hq (Real.sqrt_nonneg _) (show 0≤3*e by positivity)
  unfold l at hj' hw
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hΔ).1,(abs_le.mp hΔ).2,(abs_le.mp hj).1,
    (abs_le.mp hj).2,(abs_le.mp hj').1,(abs_le.mp hj').2,hw]

end Planar.LH
