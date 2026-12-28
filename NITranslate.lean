import NIBase

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

def off (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (p : Space n) := fun i => h i - L i p

theorem off_add (p q : Space n) :
    off L (h+t • w) (p+t • q)=off L h p+t • off L w q := by
  ext i
  simp only [off,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem off_cell (p : Space n) :
    cell L (off L h p) = (fun x => -p+x) '' cell L h := by
  ext x
  constructor
  · intro hx
    refine ⟨p+x,?_,neg_add_cancel_left _ _⟩
    intro i
    have hu := hx i
    rw [map_add]
    unfold off at hu
    linarith
  rintro ⟨y,hy,rfl⟩ i
  rw [map_add,map_neg]
  unfold off
  linarith only [hy i]

theorem Fits.shift (hf : Fits L h w) (p q : Space n) : Fits L (off L h p) (off L w q) := by
  intro t ht
  rw [← off_add,off_cell,off_cell,off_cell,hf t ht]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,_,⟨_,⟨z,hz,rfl⟩,rfl⟩,by module⟩
  rintro ⟨_,⟨y,hy,rfl⟩,_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,Set.add_mem_add hy (Set.smul_mem_smul_set hz),by module⟩

theorem scaled (L : ι → Space n →L[ℝ] ℝ) (h w : ι → ℝ) (hu : 0<u) (t : ℝ) :
    cell L (u • h+t • w)=u • cell L (h+(t/u) • w) := by
  rw [← cell_smul _ _ hu,smul_add,smul_smul,mul_div_cancel₀ _ hu.ne']

theorem Fits.minkowski (hf : Fits L h w) (hu : 0<u) (ht : 0<t) :
    cell L (u • h+t • w)=u • cell L h + t • cell L w := by
  rw [scaled L h w hu t,hf _ (div_pos ht hu)]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    dsimp only
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hu.ne']
    exact Set.add_mem_add (Set.smul_mem_smul_set hy) (Set.smul_mem_smul_set hz)
  rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨y+(t/u) • z,Set.add_mem_add hy (Set.smul_mem_smul_set hz),?_⟩
  dsimp only
  rw [smul_add,smul_smul,mul_div_cancel₀ _ hu.ne']

end Planar.NI
