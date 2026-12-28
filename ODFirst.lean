import ODMass
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

open JS LU JGTV ND Ref LK LP NA
variable {s u v y c : ℝ} {f₀ : Space 2 → ℝ} {e : planeMap}

variable {F : ℕ → Space 2 → ℝ} {m : ℕ → planeMap} {o b₀ : ℕ → Space 2}
  {X₀ : Set (Space 2)} {U : Dual 2 → ℝ} {z : Space 2}


def First (δ A : ℕ → ℝ) (a : ℝ) := Tendsto (fun j => (A j-1)/δ j) atTop (𝓝 a)
variable {X Y : ℕ → ℝ} {a b : ℝ}

theorem First.limit (h : First δ X a) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 1) := by
  unfold First at h
  have hh := (h.mul ht).add_const 1
  rw [mul_zero,zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun j => by simp only [div_mul_cancel₀ _ (hd j).ne',sub_add_cancel])

theorem First.mul (h : First δ X a) (g : First δ Y b)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    First δ (fun j => X j*Y j) (a+b) := by
  have hh := g.limit hd ht
  unfold First at *
  have hu := (h.mul hh).add g
  rw [mul_one] at hu
  exact hu.congr' (Eventually.of_forall fun j => by ring)

theorem exp_rate (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) (a : ℝ) :
    First δ (fun j => Real.exp (a*δ j)) a := by
  have hh : HasDerivAt (fun x : ℝ => Real.exp (a*x)) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).exp
  have hv := hh.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul] at hv
  have hx : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hd⟩
  simpa only [First,Function.comp_def,div_eq_inv_mul] using hv.comp hx

theorem height_rate (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) (s a : ℝ) :
    Tendsto (fun j => T s (a*δ j)/δ j) atTop (𝓝 a) := by
  have hh : HasDerivAt (fun x : ℝ => T s (a*x)) a 0 := by
    simpa [Function.comp_def] using (T_deriv s (a*0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul a)
  have hv := hh.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,T_zero,sub_zero,smul_eq_mul] at hv
  have hx : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hd⟩
  simpa only [Function.comp_def,div_eq_inv_mul] using hv.comp hx

end Planar.OD
