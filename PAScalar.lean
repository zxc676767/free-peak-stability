import PABand

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PA
open Dimension NP NJ KY LD LY OD
open JS LU JGTV ND Ref LK LP NA
variable {K : Profile₂} {G : ℕ → Profile₂}
  {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}
  {A B : Set (Space 2)} {ε δ q C : ℝ}


theorem price_area {t m k a L D : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 < C) (hq : 0 < q) (hq' : q ≤ 1+t)
    (ht : 0 < t) (hL : m*k^2*a ≤ L)
    (hw : ε = δ * (C * (1+q⁻¹))) (hD : D ≤ 8*(k*q)^2*ε*(1+ε)*a) :
    m/δ*D ≤ 32*L*C*(1+C)*(1+t)^2 := by
  have h₁ : 0 ≤ L := le_trans (by positivity) hL
  have h₂ : q+1 ≤ 2*(1+t) := by linarith only [hq',ht]
  have h₃ : q+δ*C*(q+1) ≤ (1+C)*(2*(1+t)) := by
    calc
      _ ≤ q+1+1*C*(q+1) := by gcongr; linarith
      _ = (1+C)*(q+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  calc
    _ ≤ m/δ*(8*(k*q)^2*ε*(1+ε)*a) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = 8*(m*k^2*a)*C*(q+1)*(q+δ*C*(q+1)) := by
      rw [hw]
      field_simp
      ring
    _ ≤ 8*L*C*(2*(1+t))*((1+C)*(2*(1+t))) := by gcongr
    _ = _ := by ring

end Planar.PA
