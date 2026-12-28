import NNForm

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

def ratio (h d : ι → ℝ) := J d / Real.sqrt (energy F h d)
def value (h : ι → ℝ) := sSup (ratio F J h '' {d | 0<energy F h d})

include hk hp hi hh in
theorem optimal (hj : J h=0) (hz : ∀ z, J (fun i => A i z)=0) :
    ∃ P : ι → ℝ, (∀ d, J d=mean F h d*mean F h P-pair F h d P) ∧
      value F J h=Real.sqrt (J P) ∧
      (0<value F J h → ∀ d, ratio F J h d=value F J h ↔
        ∃ t : ℝ, 0<t ∧ ∃ u : ℝ, ∃ z : Space (n+2), ∀ i, d i=t*P i+u*h i+A i z) := by
  let B := form F hk hp hi hh
  have he : ∀ d, B.ridge h d d=energy F h d := form_energy F hk hp hi hh
  have hv : ratio F J h=B.ratio h J := by ext d;rw [ratio,HP.Form.ratio,he]
  have hs : value F J h=B.score h J := by simp_rw [value,hv,HP.Form.score,he]
  have hg : J∈B.feasible h := by
    refine ⟨hj,?_⟩
    intro d hd
    obtain ⟨z,ha⟩ := (radical_iff F hk hp hi hh d).mp hd
    rw [show d=(fun i => A i z) from funext ha,hz]
  rw [hv,hs]
  obtain ⟨P,hP,hM,hT⟩ := B.maximizing (form_unit F hk hp hi hh) hg
  refine ⟨P,?_,hM,?_⟩
  · intro d
    rw [hP,B.ridge_formula]
    have hm : ∀ w, B.B w h=mean F h w := form_mean F hk hp hi hh
    rw [hm,hm]
    rfl
  intro hx d
  rw [hT hx d]
  refine exists_congr fun t => and_congr_right fun _ => exists_congr fun u => ?_
  rw [show B.Radical _ ↔ _ from radical_iff F hk hp hi hh (d-t • P-u • h)]
  refine exists_congr fun z => forall_congr' fun i => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro ht <;> linarith only [ht]

end Planar.NN
