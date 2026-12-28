import NNDensity

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

variable [Fintype ι] {A : ι → Space (n+2) →L[ℝ] ℝ} {q z : Space (n+2)}

theorem gauge_down (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) (F G : ∀ i, Frame (A i))
    (hu : u≤0) (hd : ∀ i, b i=d i+u*h i+A i z) :
    mean G h b=mean F h d+u ∧ energy G h b=energy F h d := by
  obtain ⟨w,a,y,ha,he,hw,hc,hf⟩ := realize hk.compact hp hh d
  let B : Motion (n+2) ι := ⟨A,h,w,hh,fun i => (hw i).le,hk,hc,hf⟩
  obtain ⟨P,hP⟩ := B.spectrum (p:=q) hp
  obtain ⟨Q,hQ⟩ := hP.direct (a:=a) (z:=y) (d:=d) he
  obtain ⟨hx,hy⟩ := identify (d:=d) (Q:=Q) (x:=B.X P-a) (y:=B.Z P-2*a*B.X P+a^2)
    hk hp hi F ha hQ
  have h₁ : 0<a-u := by linarith
  have h₂ : ∀ i, w i=b i+(a-u)*h i+A i (y-z) := by
    intro i
    rw [he,hd,map_sub]
    ring
  obtain ⟨R,hR⟩ := hP.direct (a:=a-u) (z:=y-z) (d:=b) h₂
  obtain ⟨hx',hy'⟩ := identify (d:=b) (Q:=R) (x:=B.X P-(a-u)) (y:=B.Z P-2*(a-u)*B.X P+(a-u)^2)
    hk hp hi G h₁ hR
  unfold energy
  rw [hx,hy,hx',hy']
  constructor <;> ring

/-- Invariance of the quadratic energy under every common infinitesimal
dilation and translation, including changes of all auxiliary frames. -/
theorem gauge (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) (F G : ∀ i, Frame (A i))
    (hd : ∀ i, b i=d i+u*h i+A i z) :
    mean G h b=mean F h d+u ∧ energy G h b=energy F h d := by
  rcases le_total u 0 with hu|hu
  · exact gauge_down hk hp hi hh F G hu hd
  have h₀ : ∀ i, d i=b i+(-u)*h i+A i (-z) := by
    intro i
    rw [hd,map_neg]
    ring
  obtain ⟨ha,hb⟩ := gauge_down hk hp hi hh G F (neg_nonpos.mpr hu) h₀
  exact ⟨by linarith only [ha],hb.symm⟩

theorem trivial_energy (hk : PR.Solid (cell A h)) (hp : ∀ i, A i q<h i)
    (hi : ∀ i, Facet A h i) (hh : ∀ i, 0≤h i) (F : ∀ i, Frame (A i))
    (hd : ∀ i, d i=u*h i+A i z) :
    mean F h d=u ∧ energy F h d=0 := by
  have h₀ : ∀ i, d i=(0 : ι → ℝ) i+u*h i+A i z := by simp [hd]
  simpa [energy,mean,mixed,linear,quadratic] using gauge hk hp hi hh F F h₀

end Planar.NN
