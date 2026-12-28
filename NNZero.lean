import NNCentered
import NNTranslation

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}
  {F : ∀ i, Frame (A i)}

/-- The dilation coefficient is prescribed. The translation is recovered
from a closed linear image, without passing to any subsequence. -/
theorem zero_iff (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) :
    energy F h d=0 ↔ ∃ z, ∀ i, d i=mean F h d*h i+A i z := by
  constructor
  · intro he
    let b := fun i => d i-mean F h d*h i
    have hd : ∀ i, b i=d i+(-mean F h d)*h i+A i 0 := by
      intro i
      rw [map_zero]
      unfold b
      ring
    obtain ⟨hm,hs⟩ := gauge hk hp hi hh F F hd
    rw [add_neg_cancel] at hm
    obtain ⟨f,hf⟩ := close hk hp hi hh hm (hs.trans he)
    obtain ⟨z,hz⟩ := translation hk.compact hp hi hf
    refine ⟨z,fun i => ?_⟩
    rw [←hz]
    unfold b
    ring
  rintro ⟨z,hz⟩
  exact (trivial_energy hk hp hi hh F hz).2

theorem positive_iff (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) :
    0<energy F h d ↔ ¬∃ (a : ℝ) (z : Space (n+2)), ∀ i, d i=a*h i+A i z := by
  constructor
  · rintro hE ⟨a,z,hz⟩
    exact hE.ne' (trivial_energy hk hp hi hh F hz).2
  intro hE
  exact lt_of_le_of_ne (density hk hp hi hh F d).1 fun he =>
    hE ⟨_,(zero_iff hk hp hi hh).mp he.symm⟩

end Planar.NN
