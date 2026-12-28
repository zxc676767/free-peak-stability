import NIDirect
import NIFacet

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND BP BL Ref
variable [Finite ι] {m : ℕ}
variable {D : ι → Space (m+2) →L[ℝ] ℝ} {q : Space (m+2)}

/-- Every signed displacement of the defining planes of a compact
full-dimensional polytope has an exact one-sided volume polynomial.
Its first two normalized coefficients give the variance deficit of
a family of actual laws, with no choice of an auxiliary mixed form. -/
theorem result (hk : PR.Solid (cell D h)) (hp : ∀ i, D i q<h i) (hh : ∀ i, 0≤h i) (d : ι → ℝ) :
    ∃ (w : ι → ℝ) (a : ℝ) (z : Space (m+2)) (x y : ℝ) (Q : Polynomial ℝ)
      (f : ℝ → ℝ → Space (m+2) → ℝ),
      0<a ∧ (∀ i, w i=d i+a*h i+D i z) ∧ (∀ i, 0<w i) ∧
      IsCompact (cell D w) ∧ Fits D h w ∧
      (∀ i, Facet D h i → (∃ b∈cell D w, D i b=w i) ∧ ∀ t>(0:ℝ), Facet D (h+t • w) i) ∧
      (∀ t>0, t*a<1 → volume.real (cell D (h+t • d))=volume.real (cell D h)*
        (1+((m+2:ℕ):ℝ)*x*t+((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*y*t^2+t^3*Q.eval t)) ∧
      0≤x^2-y ∧ ∀ s : ℝ, 0<1+((m+2:ℕ):ℝ)*s →
        (∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f s t) ∧ ∀ u>0,
          level (f s t) u=(T s u) • cell D h+t • cell D w) ∧
        Tendsto (fun t => V.errorV s (f s t)/t^2) (𝓝[>] 0) (𝓝 (x^2-y)) := by
  obtain ⟨w,a,z,ha,he,hw,hc,hf⟩ := realize hk.compact hp hh d
  let B : Motion (m+2) ι := ⟨D,h,w,hh,fun i => (hw i).le,hk,hc,hf⟩
  obtain ⟨P,hP⟩ := B.spectrum (p:=q) hp
  obtain ⟨Q,hQ⟩ := hP.direct (a:=a) (z:=z) (d:=d) he
  have eq : (B.X P-a)^2-(B.Z P-2*a*B.X P+a^2)=(B.X P)^2-B.Z P := by ring
  refine ⟨w,a,z,B.X P-a,B.Z P-2*a*B.X P+a^2,Q,B.lawFn,ha,he,hw,hc,hf,
    fun i hi => ⟨hf.attained hp hi,fun _ ht => hf.facet hp hi ht⟩,hQ,
    by rw [eq];exact hP.nonnegative,?_⟩
  intro s hs
  refine ⟨?_,by rw [eq];exact hP.variance hs⟩
  filter_upwards [eventually_mem_nhdsWithin,hP.laws hs] with t ht h
  refine ⟨h.1,?_⟩
  intro u hu
  exact (h.2.2 _ hu.le).trans (hf.minkowski (T_pos s hu) ht)

end Planar.NI
