import NISlice

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

open ND
variable {D : ι → Space (n+1) →L[ℝ] ℝ} {E : Chart n}
    {i : ι}

theorem trace_linear (h w : ι → ℝ) (t : ℝ) :
    traceHt D E I i (h+t • w) = traceHt D E I i h + t • traceHt D E I i w := by
  have he : (h i+t*w i,(0:Space n))=(h i,0)+t • ((w i,(0:Space n))) := by
    ext <;> simp
  ext j
  cases j <;> simp only [traceHt, Sum.elim_inl, Sum.elim_inr, he,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem Fits.trace_fit (hf : Fits D h w) (hi : i∈I)
    (he : ∀ x, (E x).1=D i x) :
    Fits (traceRows D E I) (traceHt D E I i h) (traceHt D E I i w) := by
  intro t ht
  rw [← trace_linear,trace_eq,trace_eq,trace_eq,hf.faces ht I]
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,hz⟩
    rw [map_add,map_smul] at hz
    exact ⟨(E x).2,⟨x,hx,Prod.ext ((he x).trans (hx.2 _ hi)) rfl⟩,
      t • (E y).2,⟨(E y).2,⟨y,hy,Prod.ext ((he y).trans (hy.2 _ hi)) rfl⟩,rfl⟩,
      congrArg Prod.snd hz⟩
  rintro ⟨a,⟨x,hx,he⟩,_,⟨b,⟨y,hy,hf'⟩,rfl⟩,rfl⟩
  exact ⟨x+t • y,Set.add_mem_add hx (Set.smul_mem_smul_set hy),
    by rw [map_add,map_smul,he,hf'];rfl⟩

theorem trace_cp (hk : IsCompact (cell D h)) :
    IsCompact (cell (traceRows D E I) (traceHt D E I i h)) := by
  rw [trace_eq]
  exact slice_compact ((compact_face hk I).image E.continuous) _

end Planar.NI
