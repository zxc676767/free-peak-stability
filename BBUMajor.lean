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

def factor (n : ℕ) (ε η r t : ℝ) :=
  2*(n:ℝ)/(n.factorial:ℝ)*(η-ε)*(t+r+1)

theorem major (hn : 1<n) (he : ε<η) (hr : 0<r) (ht : 0<t) (hd : 0<d) (hd' : d<1)
    (hu : 0<u) (y : ℝ)
    (ha : a ≤ 2*(n:ℝ)/(n.factorial:ℝ)*
      (d*(η-ε)*t+d*(η-ε)*r+d*(η-ε)*(u+d)⁻¹)) :
    Real.exp (-y)*((u+d)^n*a)/d ≤ factor n ε η r t*Real.exp (-y)*(u+1)^n := by
  have hp := sub_pos.mpr he
  have hx := add_pos hu hd
  let b := 2*(n:ℝ)/(n.factorial:ℝ)*(η-ε)*Real.exp (-y)
  have hpow : (u+d)^n*(u+d)⁻¹=(u+d)^(n-1) := by
    conv => lhs; lhs; rw [show n=n-1+1 by omega,pow_succ]
    field_simp
  have h₁ : (u+d)^n ≤ (u+1)^n := pow_le_pow_left₀ hx.le (by linarith) _
  have h₂ : (u+d)^(n-1) ≤ (u+1)^n :=
    (pow_le_pow_left₀ hx.le (by linarith : u+d ≤ u+1) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (pow_nonneg hx.le n)) (Real.exp_pos _).le) hd.le).trans ?_
  calc
    _ = b*((t+r)*(u+d)^n+(u+d)^n*(u+d)⁻¹) := by
      unfold b
      rw [div_eq_iff hd.ne']
      ring
    _ ≤ b*((t+r)*(u+1)^n+(u+1)^n) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₁ (add_pos ht hr).le) h₂)
        (by unfold b;positivity)
    _ = _ := by unfold b factor;ring

theorem dominate (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (hf : Realizes s (cut n ε) (cut n η) (mark n ε) F)
    (hr : 0<r) (ht : 0<t) (hd : 0<d) (h : Safe ε η r t d) (hy : 0<y) :
    let W := shape n ε η r t d
    let z := d • mark n ε
    let R := factor n ε η r t*Real.exp (-y)*(T s y+1)^n
    BBD.pos s (F d) W z d y ≤ R ∧ BBD.neg s (F d) W z d y ≤ R := by
  have hu := T_pos s hy
  obtain ⟨hd',h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := rho hη.2 he hu hd
  have hb := band hn hε h₁ h₂ h₃ h₄ h₅ h₆
  dsimp only at hb
  simp only [add_sub_cancel_left] at hb
  dsimp only [shape,BBD.pos,BBD.neg]
  rw [(hf _ hd).2.1 _ hy.le,actual_level hn hε hη he hu hd,shell_eq,
    shell_diff _ _ _ (add_pos hu hd),shell_diff _ _ _ (add_pos hu hd)]
  exact ⟨major hn he hr ht hd hd' hu y hb.1,major hn he hr ht hd hd' hu y hb.2⟩

end Planar.BBU
