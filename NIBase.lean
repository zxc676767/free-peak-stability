import PRSolid
import JSMix

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NI
open Dimension
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

/-- A finite half-space description. Redundant constraints are permitted. -/
def cell (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) := {x | ∀ i, L i x ≤ h i}

def face (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (I : Set ι) :=
  {x ∈ cell L h | ∀ i∈I, L i x = h i}

def Fits (L : ι → Space n →L[ℝ] ℝ) (h w : ι → ℝ) : Prop :=
  ∀ t : ℝ, 0<t → cell L (h+t • w) = cell L h + t • cell L w

theorem zero_mem (hh : ∀ i, 0 ≤ h i) : (0:Space n) ∈ cell L h := by
  intro i
  rw [map_zero]
  exact hh i

theorem closed (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) : IsClosed (cell L h) := by
  rw [cell,setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (L i).continuous continuous_const

theorem convex (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) : Convex ℝ (cell L h) := by
  intro x hx y hy a b ha hb hab i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
    (mul_le_mul_of_nonneg_left (hy i) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem mono (hb : ∀ i, h i ≤ b i) : cell L h ⊆ cell L b :=
  fun _ hx i => (hx i).trans (hb i)

theorem add_mem (hx : x ∈ cell L h) (hy : y ∈ cell L w) (ht : 0≤t) :
    x + t • y ∈ cell L (h+t • w) := by
  intro i
  rw [map_add,map_smul]
  exact add_le_add (hx i) (mul_le_mul_of_nonneg_left (hy i) ht)

theorem smul_mem (hx : x ∈ cell L h) (ht : 0≤t) : t • x ∈ cell L (t • h) := by
  intro i
  rw [map_smul]
  exact mul_le_mul_of_nonneg_left (hx i) ht

theorem cell_smul (L : ι → Space n →L[ℝ] ℝ) (h : ι → ℝ) (ht : 0<t) :
    cell L (t • h) = t • cell L h := by
  ext x
  constructor
  · intro hx
    refine ⟨t⁻¹ • x,?_,smul_inv_smul₀ ht.ne' x⟩
    intro i
    rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ ht]
    exact hx i
  rintro ⟨y,hy,rfl⟩
  exact smul_mem hy ht.le

theorem compact_face (hk : IsCompact (cell L h)) (I : Set ι) : IsCompact (face L h I) := by
  apply hk.inter_right
  change IsClosed {x | ∀ i∈I, L i x = h i}
  rw [setOf_forall]
  exact isClosed_iInter fun i => by
    change IsClosed {x | ∀ _ : i∈I, L i x = h i}
    rw [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq (L i).continuous continuous_const

variable [Finite ι]

/-- Boundedness of one polytope with a strict feasible point controls
every choice of offsets with the same normals. -/
theorem compact_any (hk : IsCompact (cell L h)) (hp : ∀ i, L i p < h i)
    (b : ι → ℝ) : IsCompact (cell L b) := by
  have hu : ∀ᶠ t in atTop, ∀ i, b i < t*(h i-L i p) := by
    refine eventually_all.mpr fun i => ?_
    exact (eventually_gt_atTop (b i/(h i-L i p))).mono fun _ ht =>
      (div_lt_iff₀ (sub_pos.mpr (hp i))).mp ht
  obtain ⟨t,hb,ht⟩ := (hu.and (eventually_gt_atTop 0)).exists
  refine (hk.image (show Continuous (fun y => t • (y-p)) by fun_prop)).of_isClosed_subset
    (closed ..) ?_
  intro x hx
  refine ⟨t⁻¹ • x+p,?_,by dsimp;rw [add_sub_cancel_right,smul_inv_smul₀ ht.ne']⟩
  intro i
  rw [map_add,map_smul,smul_eq_mul,← le_sub_iff_add_le,inv_mul_le_iff₀ ht]
  exact (hx i).trans (hb i).le

end Planar.NI
