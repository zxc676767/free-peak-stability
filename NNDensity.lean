import NNIdentify
import NILower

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

/-- A genuine family with exactly the ridge-sum variance coefficient.
All parameters s use the same geometric motion. A positive coefficient
also gives an exact inverse at every sufficiently small deficit. -/
theorem density (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) (F : ∀ i, Frame (A i)) (d : ι → ℝ) :
    0≤energy F h d ∧
    ∃ (w : ι → ℝ) (a : ℝ) (z : Space (n+2)) (f : ℝ → ℝ → Space (n+2) → ℝ),
      0<a ∧ (∀ i, w i=d i+a*h i+A i z) ∧ (∀ i, 0<w i) ∧
      IsCompact (cell A w) ∧ Fits A h w ∧
      ∀ s : ℝ, 0<1+((n+2:ℕ):ℝ)*s →
        (∀ᶠ t in 𝓝[>] (0:ℝ), Law s (f s t) ∧ ∀ u>0,
          level (f s t) u=(T s u) • cell A h+t • cell A w) ∧
        Tendsto (fun t => V.errorV s (f s t)/t^2) (𝓝[>] 0) (𝓝 (energy F h d)) ∧
        (0<energy F h d → ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝[>] 0) ∧
          Tendsto (fun ε => g ε/Real.sqrt ε) (𝓝[>] 0) (𝓝 (1/Real.sqrt (energy F h d))) ∧
          ∀ᶠ ε in 𝓝[>] (0:ℝ),
            Law s (f s (g ε)) ∧ V.errorV s (f s (g ε))=ε ∧
            FP.dist s (f s (g ε)) ≤ FP.modulus (n+2) s ε) := by
  obtain ⟨w,a,z,ha,he,hw,hc,hf⟩ := realize hk.compact hp hh d
  let B : Motion (n+2) ι := ⟨A,h,w,hh,fun i => (hw i).le,hk,hc,hf⟩
  obtain ⟨P,hP⟩ := B.spectrum (p:=q) hp
  obtain ⟨Q,hQ⟩ := hP.direct (a:=a) (z:=z) (d:=d) he
  obtain ⟨hx,hy⟩ := identify (d:=d) (Q:=Q) (x:=B.X P-a) (y:=B.Z P-2*a*B.X P+a^2)
    hk hp hi F ha hQ
  have eq : energy F h d=(B.X P)^2-B.Z P := by rw [energy,hx,hy];ring
  rw [eq]
  refine ⟨hP.nonnegative,w,a,z,B.lawFn,ha,he,hw,hc,hf,?_⟩
  intro s hs
  refine ⟨?_,hP.variance hs,?_⟩
  · filter_upwards [eventually_mem_nhdsWithin,hP.laws hs] with t ht h
    exact ⟨h.1,fun u hu => (h.2.2 _ hu.le).trans (hf.minkowski (T_pos s hu) ht)⟩
  intro ht
  obtain ⟨g,hg,hg',h⟩ := hP.exact hs ht
  exact ⟨g,hg,hg',h.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩⟩

end Planar.NN
