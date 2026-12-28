import NNBilinear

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

theorem form_unit : (form F hk hp hi hh).B h h=1 := by
  have he : ∀ i, h i=(1:ℝ)*h i+A i 0 := by simp
  obtain ⟨hx,hy⟩ := trivial_energy hk hp hi hh F he
  rw [energy,hx] at hy
  change pair F h h h=1
  rw [pair_diag]
  linarith

theorem form_mean (d : ι → ℝ) : (form F hk hp hi hh).B d h=mean F h d := by
  have he : ∀ i, (d+h) i=d i+(1:ℝ)*h i+A i 0 := by simp
  obtain ⟨hx,hy⟩ := gauge hk hp hi hh F F he
  rw [energy,energy,hx,←pair_diag,←pair_diag] at hy
  simp only [map_add,LinearMap.add_apply,pair_symm F h h d] at hy
  have hu : pair F h h h = 1 := form_unit F hk hp hi hh
  change pair F h d h=mean F h d
  linarith

theorem form_energy (d : ι → ℝ) :
    (form F hk hp hi hh).ridge h d d=energy F h d := by
  rw [HP.Form.ridge_formula,form_mean,energy,sq]
  exact congrArg (_-·) (pair_diag F h d)

theorem radical_iff (d : ι → ℝ) :
    (form F hk hp hi hh).Radical d ↔ ∃ z, ∀ i, d i=A i z := by
  let B := form F hk hp hi hh
  have hu : B.B h h=1 := form_unit F hk hp hi hh
  have hm : B.B d h=mean F h d := form_mean F hk hp hi hh d
  constructor
  · intro hd
    have hx : mean F h d=0 := hm.symm.trans (hd h)
    have he : energy F h d=0 := by
      rw [←form_energy F hk hp hi hh,HP.Form.ridge_formula,hd d,hd h,mul_zero,sub_zero]
    obtain ⟨z,hz⟩ := (zero_iff hk hp hi hh).mp he
    exact ⟨z,fun i => by simpa only [hx,zero_mul,zero_add] using hz i⟩
  rintro ⟨z,hz⟩
  obtain ⟨hx,he⟩ := trivial_energy hk hp hi hh F
    (show ∀ i, d i=(0:ℝ)*h i+A i z by simpa using hz)
  apply (B.null_iff hu (hm.trans hx)).mp
  rw [energy,hx] at he
  change pair F h d d=0
  rw [pair_diag]
  linarith

end Planar.NN
