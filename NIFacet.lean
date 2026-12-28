import NIRealize

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable [Finite ι]

/-- A row represents an actual facet if its equality plane contains
a point where all the other defining inequalities are strict.
A common strict feasible point rules out zero rows. -/
def Facet (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : Prop :=
  ∃ x, L i x=h i ∧ ∀ j, j≠i → L j x<h j

theorem Fits.attained (hf : Fits L h w) (hp : ∀ i, L i p<h i) {i : ι}
    (hi : Facet L h i) :
    ∃ z∈cell L w, L i z=w i := by
  obtain ⟨x,hx,hs⟩ := hi
  let y := (w i/(h i-L i p)) • (x-p)
  have hy : L i y=w i := by
    unfold y
    rw [map_smul,map_sub,hx,smul_eq_mul,div_mul_cancel₀ _ (sub_pos.mpr (hp i)).ne']
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, L j (x+t • y) ≤ (h+t • w) j := by
    refine eventually_all.mpr fun j => ?_
    by_cases he : j=i
    · subst j
      exact Eventually.of_forall fun t => by rw [map_add,map_smul,hx,hy];exact le_rfl
    have hc : Continuous (fun t : ℝ => L j (x+t • y)-(h j+t*w j)) := by fun_prop
    have h₀ : L j (x+(0:ℝ) • y)-(h j+0*w j)<0 := by simpa using sub_neg.mpr (hs j he)
    exact ((hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.eventually_lt_const h₀).mono
      fun _ ht => (sub_neg.mp ht).le
  obtain ⟨t,ht,hz⟩ := (eventually_mem_nhdsWithin.and hu).exists
  change 0<t at ht
  change x+t • y∈cell L (h+t • w) at hz
  rw [hf _ ht] at hz
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,he⟩ := hz
  refine ⟨b,hb,le_antisymm (hb i) ?_⟩
  have h₁ := congrArg (L i) he
  dsimp only at h₁
  rw [map_add,map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul] at h₁
  exact le_of_mul_le_mul_left (by linarith only [ha i,h₁]) ht

theorem Fits.facet (hf : Fits L h w) (hp : ∀ i, L i p<h i) {i : ι}
    (hi : Facet L h i) (ht : 0<t) :
    Facet L (h+t • w) i := by
  obtain ⟨z,hz,he⟩ := hf.attained hp hi
  obtain ⟨x,hx,hs⟩ := hi
  refine ⟨x+t • z,by rw [map_add,map_smul,hx,he];rfl,?_⟩
  intro j hj
  rw [map_add,map_smul]
  exact add_lt_add_of_lt_of_le (hs j hj) (mul_le_mul_of_nonneg_left (hz j) ht.le)

end Planar.NI
