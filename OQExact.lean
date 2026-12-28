import OQUniform
import OQTransfer

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

variable {m : ℕ} {X Y Z W : Set (Space (m+2))}
  {S T L : ℕ → Set (Space (m+2))}

/-- A direct sharp limit under compact representation of the rescaled
support variation. No assumption on the size of the volume excess. -/
theorem exact_limit (hx : PR.Solid X) (hz : PR.Solid Z) (hw : PR.Solid W)
    (ha : ∀ j, PR.Solid (S j)) (hb : ∀ j, PR.Solid (T j))
    {F G : ℕ → Set (Space (m+2))}
    (hf : ∀ j, PR.Solid (F j)) (hg : ∀ j, PR.Solid (G j))
    (hS : Near X S) (hT : Near X T) (hF : Near Z F) (hG : Near W G)
    (hδ : ∀ j, 0<δ j) (he : ∀ j, Diff (S j) (T j) (F j) (G j) (δ j))
    (h₁ : ∀ j, volume.real (S j)=1) (h₂ : ∀ j, volume.real (T j)=1) :
    volume.real X=1 ∧ linear X Z W=0 ∧
      ∀ t∈Ioo (0:ℝ) 1, Tendsto (fun j => excess (S j) (T j) (δ j) t) atTop
        (𝓝 (((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*Q X Z W)) := by
  have hu : volume.real X=1 := tendsto_nhds_unique (hS.mass hx ha)
    (tendsto_const_nhds.congr fun j => (h₁ j).symm)
  choose f hf' hf'' using fun j => flat (ha j) (hb j) (h₁ j) (h₂ j)
  have hv : linear X Z W=0 := by
    have hl := (variation_limit hx hz hw ha hb hf hg hS hT hF hG hδ he hf').1
    simp_rw [hf'',zero_div] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨hu,hv,?_⟩
  intro t ht
  choose r hr hr' using fun j => bend (ha j) (hb j) (h₁ j) (h₂ j) ht (δ j)
  have hl := (variation_limit hx hz hw ha hb hf hg hS hT hF hG hδ he hr).2
  have hs := hl.const_mul (-(t*(1-t)/2))
  have hi : ((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)/2*t*(1-t)*Q X Z W= -(t*(1-t)/2)*quadratic X Z W := by
    rw [Q,hu,hv]
    field_simp
    ring
  rw [hi]
  exact hs.congr (fun j => (hr' j).symm)

end Planar.OQ
