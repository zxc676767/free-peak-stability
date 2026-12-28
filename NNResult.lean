import NNAttain
import NNOrigin

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}
    (F : ∀ i, Frame (A i)) (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i)
    (J : (ι → ℝ) →ₗ[ℝ] ℝ)

include hk hp hi hh in
theorem value_positive (hj : J h=0) (hz : ∀ z, J (fun i => A i z)=0) :
    0<value F J h ↔ J≠0 := by
  obtain ⟨P,hP,hV,_⟩ := optimal F hk hp hi hh J hj hz
  rw [hV,Real.sqrt_pos]
  constructor
  · intro h he;rw [he,LinearMap.zero_apply] at h;exact lt_irrefl _ h
  intro hJ
  let B := form F hk hp hi hh
  have hm : ∀ d, B.B d h=mean F h d := form_mean F hk hp hi hh
  have he (d) : J d=B.ridge h d P := by rw [hP,B.ridge_formula,hm,hm];rfl
  have hu : B.B h h=1 := form_unit F hk hp hi hh
  rw [he]
  refine lt_of_le_of_ne (B.ridge_psd hu P) ?_
  intro h₀
  have h₁ := LinearMap.mem_ker.mp ((B.ridge_ker_iff hu P).mp h₀.symm)
  apply hJ
  apply LinearMap.ext
  intro d
  rw [he,B.ridge_symm,h₁]

include hk hp hi hh in
theorem sharp_bound (hj : J h=0) (hz : ∀ z, J (fun i => A i z)=0) (d : ι → ℝ) :
    |J d| ≤ value F J h*Real.sqrt (energy F h d) := by
  obtain ⟨P,hP,hV,_⟩ := optimal F hk hp hi hh J hj hz
  let B := form F hk hp hi hh
  have hm : ∀ d, B.B d h=mean F h d := form_mean F hk hp hi hh
  have he (d) : J d=B.ridge h d P := by rw [hP,B.ridge_formula,hm,hm];rfl
  have hu : B.B h h=1 := form_unit F hk hp hi hh
  have ha : energy F h d=B.ridge h d d := (form_energy F hk hp hi hh d).symm
  rw [hV,he,he,ha]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (B.ridge_psd hu P),Real.sq_sqrt (B.ridge_psd hu d),mul_comm]
  exact B.ridge_cs hu d P

end Planar.NN
