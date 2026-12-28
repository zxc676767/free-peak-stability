import ONExtract
import ONScale

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B W : Set (Space n)}

open Polynomial
variable {P : ℕ → Polynomial ℝ} {Q : Polynomial ℝ} {S : Set ℝ}

variable {δ f : ℕ → ℝ}

theorem norm_limit (m : ℕ)
    (hδ : ∀ j, 0<δ j) (h₀ : Tendsto δ atTop (𝓝 0))
    (h : Jet (fun j => rescale (δ j) (P j)) Q) (hf : Tendsto f atTop (𝓝 t)) :
    Tendsto (fun j => (P j).eval (f j)) atTop (𝓝 1) ∧
    Tendsto (fun j => logSlope m (P j) (f j)/δ j^2) atTop
      (𝓝 (Q.derivative.eval t/((m+2:ℕ):ℝ))) ∧
    Tendsto (fun j => curvature m (P j) (f j)/δ j^2) atTop
      (𝓝 (-Q.derivative.derivative.eval t/(((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)))) := by
  obtain ⟨hv,hd,hs⟩ := h f t hf
  have ht : Tendsto (fun j => (P j).eval (f j)) atTop (𝓝 1) := by
    have hu := (hv.mul (h₀.pow 2)).add_const 1
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at hu
    refine hu.congr fun j => ?_
    rw [rescale_eval,div_mul_cancel₀ _ (sq_pos_of_pos (hδ j)).ne',sub_add_cancel]
  have hd' : Tendsto (fun j => logSlope m (P j) (f j)/δ j^2) atTop
      (𝓝 (Q.derivative.eval t/((m+2:ℕ):ℝ))) := by
    have hu := hd.div (ht.const_mul ((m+2:ℕ):ℝ)) (by positivity)
    rw [mul_one] at hu
    exact hu.congr fun j => (rescale_slope m (δ j) (P j) (f j)).symm
  refine ⟨ht,hd',?_⟩
  have hu := hs.div (ht.const_mul (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ))) (by positivity)
  have hw := ((h₀.pow 2).mul (hd'.pow 2)).sub hu
  rw [zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_one,zero_sub,←neg_div] at hw
  exact hw.congr fun j => (rescale_curvature m (hδ j) (P j) (f j)).symm

end Planar.ON
