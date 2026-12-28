import IDEOpt
import ICZPrice

noncomputable section
open MeasureTheory Set
namespace Planar.BBJ
open Ref XT YH ICZ
variable {c y : ℝ}

theorem gamma (hy : 0<y) :
    YH.massTo 3 0 y = 6 - Real.exp (-y)*(6+6*y+3*y^2+y^3) := by
  have h₀ := XT.split hy (w_int (n:=0) (s:=0) (by norm_num))
  have h₁ := w_primitive (n:=1) (by decide) 0 hy
  have h₂ := w_primitive (n:=2) (by decide) 0 hy
  have h₃ := w_primitive (n:=3) (by decide) 0 hy
  unfold YH.massTo
  norm_num [w,T,integral_exp_neg_Ioi] at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,h₃]

theorem J : FG.J 3 0 0 = 6 := by
  have h₀ : FG.J 0 0 0 = 1 := by
    rw [←XT.mass]
    simp [w,integral_exp_neg_Ioi]
  have h₁ := w_step (n:=1) (s:=0) (by decide) (by norm_num)
  have h₂ := w_step (n:=2) (s:=0) (by decide) (by norm_num)
  have h₃ := w_step (n:=3) (s:=0) (by decide) (by norm_num)
  norm_num at h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

theorem ordinary (hc : c∈Ioo (-1:ℝ) 1) :
    let y := YH.b 3 0 c
    6 - Real.exp (-y)*(6+6*y+3*y^2+y^3) = 6*((1+c)/2) ∧
    YH.price 3 0 c = Real.exp (-y)*y^3/9 := by
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  dsimp only
  rw [←gamma (b_pos hs hc),massTo,b_mass hs hc,price_formula (by decide) hs hc,J]
  norm_num [w,T]
  constructor <;> ring

theorem star (hc : c∈Ioo (-1:ℝ) 1) :
    let y := ICZ.bStar 3 0 c
    6 - Real.exp (-y)*(6+6*y+3*y^2) = 6*((1+c)/2) ∧
    ICZ.priceStar 3 0 c = Real.exp (-y)*y^2/3 := by
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have h := bStar_mass (by decide) hs hc
  rw [gamma (bStar_pos (by decide) hs hc),J] at h
  dsimp only
  rw [priceStar_formula (by decide) hs hc,J]
  norm_num [w,T] at h ⊢
  exact ⟨by linarith only [h],by ring⟩

theorem balance (hc : c∈Ioo (-1:ℝ) 1) (hb : IDE.Balance 3 0 c 0 1 1) :
    1 / YH.b 3 0 (-c) + 2/(3*ICZ.bStar 3 0 (-c)) = 2/3 := by
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  have h₁ := b_pos hs (YJ.flip hc)
  have h₂ := bStar_pos (by decide) hs (YJ.flip hc)
  rw [IDE.Balance,aStar_eq (by decide) hs] at hb
  norm_num [YH.a,invRad,YH.q,T] at hb
  field_simp at hb ⊢
  linarith only [hb]

end Planar.BBJ
