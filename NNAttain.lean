import NNOptimal

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open ND BP BL Ref
variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q : Space (n+2)}
    (F : ∀ i, Frame (A i)) (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i)
    (J : (ι → ℝ) →ₗ[ℝ] ℝ)

include hk hp hi hh in
theorem attained (hj : J h=0) (hz : ∀ z, J (fun i => A i z)=0)
    (ht : 0<value F J h) :
    ∃ (w : ι → ℝ) (f : ℝ → ℝ → Space (n+2) → ℝ),
      (∀ i, 0<w i) ∧ IsCompact (cell A w) ∧ Fits A h w ∧
      0<energy F h w ∧ ratio F J h w=value F J h ∧
      ∀ s : ℝ, 0<1+((n+2:ℕ):ℝ)*s →
        (∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f s t) ∧ ∀ u>0,
          level (f s t) u=(T s u) • cell A h+t • cell A w) ∧
        Tendsto (fun t => V.errorV s (f s t)/t^2) (𝓝[>] 0) (𝓝 (energy F h w)) := by
  obtain ⟨P,hP,hV,hT⟩ := optimal F hk hp hi hh J hj hz
  obtain ⟨_,w,a,z,f,ha,he,hw,hc,hf,hv⟩ := density hk hp hi hh F P
  have h₀ := (gauge hk hp hi hh F F he).2
  have hu : 0<energy F h P := by
    rw [hV,Real.sqrt_pos,hP,pair_diag] at ht
    rwa [energy,sq]
  refine ⟨w,f,hw,hc,hf,h₀.symm ▸ hu,(hT ht w).mpr ⟨1,one_pos,a,z,?_⟩,?_⟩
  · intro i; rw [one_mul,he]
  intro s hs
  rw [h₀]
  exact ⟨(hv s hs).1,(hv s hs).2.1⟩

end Planar.NN
