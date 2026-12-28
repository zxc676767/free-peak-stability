import ONFacet
import ONCancel
import ONMinkowski

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ON
open Dimension NI ND
variable {n : ℕ} {ι κ : Type} {L : ι → Space n →L[ℝ] ℝ}
  {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}
  {A B C : Set (Space n)}

def offset (h w : ι → ℝ) (t : ℝ) := (1-t) • h+t • w

def segment (A B : Set (Space n)) (t : ℝ) := (1-t) • A+t • B

structure Fan (A B : Set (Space n)) (L : ι → Space n →L[ℝ] ℝ) (h w : ι → ℝ) : Prop where
  left : PR.Solid A
  right : PR.Solid B
  combined : ∀ u v : ℝ, 0≤u → 0≤v → 0<u+v → cell L (u • h+v • w)=u • A+v • B
  face : ∀ t∈Ioo (0:ℝ) 1, ∀ i, Facet L (offset h w t) i
  nonzero : ∀ i, L i ≠ 0

theorem common (ha : PR.Solid A) (hb : PR.Solid B) (ha' : Polytope A) (hb' : Polytope B) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Space n →L[ℝ] ℝ) (h w : ι → ℝ),
      Fan A B L h w := by
  obtain ⟨κ,hκ,D,b,he⟩ := ha'.add hb'
  obtain ⟨ι,hι,L,c,hL,hs⟩ := minimal D b
  have hm := he.trans hL
  obtain ⟨⟨p,hp⟩,hi⟩ := hs.facets (hm ▸ solid_add ha hb)
  have hv (i : ι) : ∃ x∈A, ∃ y∈B, L i (x+y)=c i ∧ ∀ j, j≠i → L j (x+y)<c j := by
    obtain ⟨z,hz,hw⟩ := hi i
    have h : z∈A+B := by
      rw [hm]
      intro j
      by_cases hj : j=i
      · subst j;exact hz.le
      exact (hw j hj).le
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    exact ⟨x,hx,y,hy,hz,hw⟩
  choose x hx y hy heq hstrict using hv
  let h := fun i => L i (x i)
  let w := fun i => L i (y i)
  have he' : c=h+w := by
    ext i
    rw [←heq i,map_add];rfl
  have hr (u) (hu : u∈A) (v) (hv : v∈B) (i : ι) : L i u+L i v≤h i+w i := by
    have hu' : u+v∈cell L c := hm ▸ Set.add_mem_add hu hv
    rw [he'] at hu'
    rw [←map_add]
    exact hu' i
  have hA : A ⊆ cell L h := fun u hu i => le_of_add_le_add_right (hr u hu (y i) (hy i) i)
  have hB : B ⊆ cell L w := fun v hv i => le_of_add_le_add_left (hr (x i) (hx i) v hv i)
  rw [he'] at hm hstrict
  refine ⟨ι,hι,L,h,w,ha,hb,fun _ _ => cancel ha hb hm hA hB,?_,?_⟩
  · intro t ht i
    refine ⟨(1-t) • x i+t • y i,by rw [map_add,map_smul,map_smul];rfl,?_⟩
    intro j hj
    have hh := hstrict i j hj
    rw [map_add,Pi.add_apply] at hh
    rw [map_add,map_smul,map_smul]
    rcases (hA (hx i) j).eq_or_lt with hu|hu
    · have hs : L j (y i)<w j := by linarith only [hh,hu]
      rw [hu]
      exact add_lt_add_left (mul_lt_mul_of_pos_left hs ht.1) _
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu (sub_pos.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hB (hy i) j) ht.1.le)
  intro i hz
  have hp' := hp i
  have hx' := heq i
  rw [hz] at hp' hx'
  exact hp'.ne hx'

end Planar.ON
