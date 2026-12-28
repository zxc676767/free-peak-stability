import BDDTrial
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d β r δ y : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

open BBD
/-- A common peak window of width r works for all δ ≤ r. Its error
vanishes identically when the unnormalized comparison peak is no higher
than the original peak. -/
theorem gauge (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : PR.Solid K) (h₀ : 0∈K) (z : Space n) (hr : 0<r) (hδ : δ≤r) :
    let U := HI.slice f (M f)
    let X := fun y => shell K z (T s y+T (-s) δ)
    IntegrableOn (fee U X) (Ioi 0) ∧ IntegrableOn (fee X U) (Ioi 0) ∧
    FP.dist s f ≤ M f * (max
      (∫ y in Ioi 0, fee U X y) (∫ y in Ioi 0, fee X U y)
      + r*(Real.exp r*max (T (-s) δ) 0^n*volume.real K)) := by
  intro U X
  obtain ⟨c,g,hc,hg,hm,_,hp⟩ := BDD.trial hn hs hf hk h₀ z δ
  let Y := HI.slice g (M f/c⁻¹)
  have he : Y =ᵐ[volume] X := by
    filter_upwards [show ∀ᵐ y : ℝ, y≠ -δ from by simp [ae_iff]] with y hy
    exact (rescale hc _ _ _).symm.trans (hp y hy)
  have he₁ : fee U Y =ᵐ[volume] fee U X := by
    filter_upwards [he] with y hy
    rw [fee,fee,hy]
  have he₂ : fee Y U =ᵐ[volume] fee X U := by
    filter_upwards [he] with y hy
    rw [fee,fee,hy]
  let L := Real.exp r*max (T (-s) δ) 0^n*volume.real K
  have hL : 0≤L := mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (le_max_right _ _) _)) hk.pos.le
  have h₁ (y) (hy : y<0) : U y=∅ := JGTV.no_above hf hy
  have h₂ (y) (hy : y< -r) : X y=∅ :=
    shell_nonpos _ _ (not_lt.mp ((radius _ _ _).not.mpr
      (not_lt.mpr (hy.le.trans (neg_le_neg hδ)))))
  obtain ⟨hi,hj,ht⟩ := fee_bound hf.M_eq.1 (inv_pos.mpr hc) hf hg
  have hA := tail (R:=fee U X) (S:=fee U X) (C:=L) hr (hi.congr he₁) (fun _ _ => rfl)
    (fun y hy => by
      simp only [fee,h₁ _ (hy.trans (neg_neg_of_pos hr)),empty_diff,measureReal_empty,mul_zero])
    (fun y hy => by
      simpa only [fee,h₁ _ hy.2,empty_diff,measureReal_empty,mul_zero] using hL)
  have hB := tail (R:=fee X U) (S:=fee X U) (C:=L) hr (hj.congr he₂) (fun _ _ => rfl)
    (fun y hy => by simp only [fee,h₂ _ hy,empty_diff,measureReal_empty,mul_zero])
    (fun y hy => by rw [fee,h₁ _ hy.2,diff_empty]; exact BDD.overhang hk hy z)
  refine ⟨hA.1,hB.1,(FP.upper hg hm).trans (ht.trans ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hf.M_eq.1.le
  rw [integral_congr_ae he₁,integral_congr_ae he₂]
  exact max_le (hA.2.trans (add_le_add_right (le_max_left _ _) _))
    (hB.2.trans (add_le_add_right (le_max_right _ _) _))

end Planar.BDD
