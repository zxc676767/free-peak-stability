import LHSurface
import Mathlib.Topology.MetricSpace.Closeds

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LH
open Dimension ND BP Ref CX JS JGTV KL.Plane
variable {A B C P U X Y : Set (Space 2)} {s u v a b x y t l r c d e R : ℝ}
variable {z : Space 2} {f : Space 2 → ℝ}
variable {K : Set (Space 2)}

open Metric TopologicalSpace
variable {D : ℕ → Set (Space 2)}

theorem selection (hS : IsCompact A) (hd : ∀ i, Body (D i)) (hs : ∀ i, D i ⊆ A) :
    ∃ K : Set (Space 2), IsCompact K ∧ K.Nonempty ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun i => hausdorffDist K (D (φ i))) atTop (𝓝 0) := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hS
  let G := fun i : ℕ => (Subtype.val : A → Space 2) ⁻¹' D i
  have hg (i) : IsCompact (G i) := ((hd i).compact.isClosed.preimage continuous_subtype_val).isCompact
  have hgn (i) : (G i).Nonempty := by
    obtain ⟨x,hx⟩ := (hd i).nonempty
    exact ⟨⟨x,hs i hx⟩,hx⟩
  let F := fun i => (⟨⟨G i,hg i⟩,hgn i⟩ : NonemptyCompacts A)
  obtain ⟨Q,_,φ,hφ,hq⟩ := isCompact_univ.tendsto_subseq (x:=F) (fun _ => mem_univ _)
  refine ⟨Subtype.val '' (Q : Set A),Q.isCompact.image continuous_subtype_val,
    Q.nonempty.image _,φ,hφ,?_⟩
  have hh := (tendsto_const_nhds (x:=Q)).dist hq
  rw [dist_self] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have he : Subtype.val '' (G (φ i))=D (φ i) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    intro hx
    exact ⟨⟨x,hs _ hx⟩,hx,rfl⟩
  change hausdorffDist (Q : Set A) (G (φ i))=hausdorffDist (Subtype.val '' (Q : Set A)) (D (φ i))
  rw [←he,hausdorffDist_image isometry_subtype_coe]

theorem closed_convex (hK : IsCompact K) (hkn : K.Nonempty)
    (hd : ∀ i, Body (D i)) (he : Tendsto (fun i => hausdorffDist K (D i)) atTop (𝓝 0))
    (h₀ : ∀ i, 0∈D i) : Body K ∧ 0∈K := by
  have hf (i) := hausdorffEdist_ne_top_of_nonempty_of_bounded hkn
    (hd i).nonempty hK.isBounded (hd i).compact.isBounded
  have h (x : Space 2) (hp : ∀ ε>0, ∀ᶠ i in atTop, ∃ y∈D i, dist x y < ε) : x ∈ K := by
    rw [← hK.isClosed.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨i,⟨y,hy,he'⟩,hi⟩ := ((hp (ε/2) (half_pos hε)).and
      (he.eventually_lt_const (half_pos hε))).exists
    obtain ⟨z,hz,hz'⟩ := exists_dist_lt_of_hausdorffDist_lt' hy hi (hf i)
    exact ⟨z,hz,lt_of_le_of_lt (dist_triangle x y z)
      ((add_lt_add he' (by rwa [dist_comm])).trans_eq (add_halves _))⟩
  refine ⟨⟨hK,?_,hkn⟩,h 0 (fun ε hε => Eventually.of_forall
    fun i => ⟨0,h₀ i,by rwa [dist_self]⟩)⟩
  intro x hx y hy a b ha hb hab
  apply h
  intro ε hε
  filter_upwards [he.eventually_lt_const (half_pos hε)] with i hi
  obtain ⟨p,hp,hp'⟩ := exists_dist_lt_of_hausdorffDist_lt hx hi (hf i)
  obtain ⟨q,hq,hq'⟩ := exists_dist_lt_of_hausdorffDist_lt hy hi (hf i)
  refine ⟨_,(hd i).convex hp hq ha hb hab,?_⟩
  refine lt_of_le_of_lt (dist_add_add_le _ _ _ _) ?_
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left hp'.le ha,mul_le_mul_of_nonneg_left hq'.le hb,
    congrArg (fun u => u*ε) hab,hε]

end Planar.LH
