import NIChart

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND

theorem Fits.faces (hf : Fits L h w) (ht : 0<t) (I : Set ι) :
    face L (h+t • w) I = face L h I + t • face L w I := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    rw [hf t ht] at hz
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := hz
    have he' (i) (hi : i∈I) : L i x=h i ∧ L i y=w i := by
      have hu := he i hi
      rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hu
      have hv := mul_le_mul_of_nonneg_left (hy i) ht.le
      refine ⟨by linarith only [hu,hv,hx i],mul_left_cancel₀ ht.ne' ?_⟩
      linarith only [hu,hv,hx i]
    exact ⟨x,⟨hx,fun i hi => (he' i hi).1⟩,t • y,
      ⟨y,⟨hy,fun i hi => (he' i hi).2⟩,rfl⟩,rfl⟩
  rintro ⟨x,⟨hx,he⟩,_,⟨y,⟨hy,hf⟩,rfl⟩,rfl⟩
  refine ⟨add_mem hx hy ht.le,fun i hi => ?_⟩
  rw [map_add,map_smul,he i hi,hf i hi]
  rfl

variable {D : ι → Space (n+1) →L[ℝ] ℝ}
def traceRows (D : ι → Space (n+1) →L[ℝ] ℝ) (E : Chart n) (I : Set ι) :
    ι ⊕ I → Space n →L[ℝ] ℝ :=
  let g (i : ι) := (D i).comp <| E.symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.inr ℝ ℝ (Space n)
  Sum.elim g (fun i => -g i)

def traceHt (D : ι → Space (n+1) →L[ℝ] ℝ) (E : Chart n) (I : Set ι)
    (i : ι) (h : ι → ℝ) : ι ⊕ I → ℝ :=
  let a (j : ι) := h j-D j (E.symm (h i,0))
  Sum.elim a (fun j => -a j)

theorem trace_eq (D : ι → Space (n+1) →L[ℝ] ℝ) (E : Chart n) (I : Set ι)
    (i : ι) (h : ι → ℝ) :
    cell (traceRows D E I) (traceHt D E I i h) = slice (E '' face D h I) (h i) := by
  ext z
  have he (j : ι) : D j (E.symm (h i,z)) =
      D j (E.symm (h i,0)) + D j (E.symm (0,z)) := by
    rw [← map_add,← map_add]
    simp
  constructor
  · intro hz
    refine ⟨_,?_,E.apply_symm_apply (h i,z)⟩
    have hb (j : ι) : D j (E.symm (0,z)) ≤ h j-D j (E.symm (h i,0)) := hz (.inl j)
    constructor
    · intro j
      rw [he]
      linarith only [hb j]
    intro j hj
    have hu : -(D j (E.symm (0,z))) ≤ -(h j-D j (E.symm (h i,0))) := hz (.inr ⟨j,hj⟩)
    rw [he]
    linarith only [hu,hb j]
  rintro ⟨y,⟨hy,heq⟩,hyz⟩
  have hh : y=E.symm (h i,z) := by rw [← hyz,E.symm_apply_apply]
  subst y
  rintro (j|⟨j,hj⟩)
  · change D j (E.symm (0,z)) ≤ h j-D j (E.symm (h i,0))
    linarith only [he j,hy j]
  change -(D j (E.symm (0,z))) ≤ -(h j-D j (E.symm (h i,0)))
  linarith only [he j,heq j hj]

end Planar.NI
