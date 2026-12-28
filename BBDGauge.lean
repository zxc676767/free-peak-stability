import BBDBalance
import BBDTail
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBD
open Dimension ND Ref BL HI HG JGTV
variable {n : ℕ} {s a r δ c y : ℝ} {W : Set (Space n)} {p : Space n}
  {f g : Space n → ℝ}

/-- The two one-sided costs are integrated separately before taking the maximum.
The additional term accounts for the entire height interval above the input peak. -/
theorem gauge (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hW : PR.Solid W) (h₀ : 0∈W) (p : Space n) (hδ : 0<δ) :
    IntegrableOn (fun y => Real.exp (-y)*
      volume.real (level f y \ BL.shell W p (T s y+T (-s) δ))) (Ioi 0) ∧
    IntegrableOn (fun y => Real.exp (-y)*
      volume.real (BL.shell W p (T s y+T (-s) δ) \ level f y)) (Ioi 0) ∧
    FP.dist s f ≤ M f * (max
      (∫ y in Ioi 0, Real.exp (-y)*volume.real (level f y \ BL.shell W p (T s y+T (-s) δ)))
      (∫ y in Ioi 0, Real.exp (-y)*volume.real (BL.shell W p (T s y+T (-s) δ) \ level f y))
        + δ*Real.exp δ*T (-s) δ^n*volume.real W) := by
  obtain ⟨c,g,hc,hg,hm,_,hp,hz⟩ := trial hn hs hf hW h₀ p δ
  have he (y : ℝ) : HI.slice g (M f/c⁻¹) y = HI.slice (c⁻¹ • g) (M f) y :=
    (rescale hc _ _ _).symm
  let U := HI.slice f (M f)
  let V := HI.slice g (M f/c⁻¹)
  let X := fun y => shell W p (T s y+T (-s) δ)
  let C := Real.exp δ*T (-s) δ^n*volume.real W
  have hC : 0≤C := (mul_pos (mul_pos (Real.exp_pos _) (pow_pos (T_pos _ hδ) n)) hW.pos).le
  have h₁ (y) (hy : y<0) : U y=∅ := no_above hf hy
  have h₂ (y) (hy : y< -δ) : V y=∅ := (he y).trans (hz _ hy)
  have h₃ (y) (hy : -δ<y) : V y=X y := (he y).trans (hp _ hy)
  obtain ⟨hi,hj,ht⟩ := fee_bound hf.M_eq.1 (inv_pos.mpr hc) hf hg
  have hA : IntegrableOn (fee U X) (Ioi 0) ∧
      (∫ y, fee U V y) ≤ (∫ y in Ioi 0, fee U X y)+δ*C := by
    apply tail (R:=fee U V) (S:=fee U X) hδ hi
    · intro y hy
      rw [fee,fee,h₃ y ((neg_neg_of_pos hδ).trans hy)]
    · intro y hy
      simp only [fee,h₁ _ (hy.trans (neg_neg_of_pos hδ)),empty_diff,measureReal_empty,mul_zero]
    intro y hy
    simpa only [fee,h₁ _ hy.2,empty_diff,measureReal_empty,mul_zero] using hC
  have hB : IntegrableOn (fee X U) (Ioi 0) ∧
      (∫ y, fee V U y) ≤ (∫ y in Ioi 0, fee X U y)+δ*C := by
    apply tail (R:=fee V U) (S:=fee X U) hδ hj
    · intro y hy
      rw [fee,fee,h₃ y ((neg_neg_of_pos hδ).trans hy)]
    · intro y hy
      simp only [fee,h₂ _ hy,empty_diff,measureReal_empty,mul_zero]
    intro y hy
    rw [fee,h₁ _ hy.2,h₃ _ hy.1,diff_empty]
    exact overhang hW hy p
  refine ⟨hA.1,hB.1,(FP.upper hg hm).trans (ht.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hf.M_eq.1.le
  rw [show δ*Real.exp δ*T (-s) δ^n*volume.real W = δ*C by unfold C;ring]
  exact max_le (hA.2.trans (add_le_add_right (le_max_left _ _) _))
    (hB.2.trans (add_le_add_right (le_max_right _ _) _))

end Planar.BBD

