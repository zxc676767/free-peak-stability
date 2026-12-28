import BBUShape
import BBUBand
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBU
open ND BBG Dimension Ref HG BAV NP
variable {n : ℕ} {s c d y r t a b z u v w ε η ρ δ X : ℝ} {K P W A : Set (Space n)}
  {x p : Space n} {f g : Space n → ℝ}

variable {F : ℝ → Space n → ℝ} {D : ℕ → ℝ}

set_option maxHeartbeats 700000 in
theorem formula (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (hf : Realizes s (cut n ε) (cut n η) (mark n ε) F) (hd : 0<d) (h : Safe ε η r t d) (hy : 0<y) :
    let W := shape n ε η r t d
    let z := d • mark n ε
    let A := T s y+d
    let b := Real.exp (-y)*A^n*(η-ε)
    BBD.pos s (F d) W z d y = b*miss n ε (d*(η-ε)) r t A⁻¹ ∧
    BBD.neg s (F d) W z d y = b*extra n ε (d*(η-ε)) r t A⁻¹ := by
  intro W z A b
  have hu := T_pos s hy
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := rho hη.2 he hu hd
  have hv := loss hn hε.1 h₁ h₂ h₃ h₄ h₅ h₆
    (fun _ hh => capPyrOpen_volume hn hε.1 h₁ hh)
  have hw := gain hn hε.1 h₁ h₂ h₃ h₄ h₅ h₆ (capPyrOpen_volume hn hε.1 h₁ h₅)
  have hr := ratios hn (mul_pos hd (sub_pos.mpr he)) ε r t A⁻¹
  dsimp only [W,z,b,A,shape,BBD.pos,BBD.neg]
  rw [(hf _ hd).2.1 _ hy.le,actual_level hn hε hη he hu hd,shell_eq,
    shell_diff _ _ _ (add_pos hu hd),shell_diff _ _ _ (add_pos hu hd),hv,hw,hr.1,hr.2]
  try unfold A
  constructor <;> field_simp <;> ring

end Planar.BBU
