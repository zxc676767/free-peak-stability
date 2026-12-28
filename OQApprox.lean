import ONSharp
import MDVolume

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

theorem intersect (hA : Polytope A) (hB : Polytope B) : Polytope (A∩B) := by
  obtain ⟨ι,hι,L,h,rfl⟩ := hA
  obtain ⟨κ,hκ,M,w,rfl⟩ := hB
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim L M,Sum.elim h w,?_⟩
  ext x
  exact ⟨fun hx i => by cases i with
    | inl i => exact hx.1 i
    | inr i => exact hx.2 i,
    fun hx => ⟨fun i => hx (.inl i),fun i => hx (.inr i)⟩⟩

theorem box (e : Space n ≃L[ℝ] (Fin n → ℝ)) (hr : 0≤r) : 
    Polytope (e ⁻¹' closedBall 0 r) := by
  let f : Fin n → Space n →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  refine ⟨Fin n ⊕ Fin n,inferInstance,Sum.elim f (-f),fun _ => r,?_⟩
  ext x
  rw [mem_preimage,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs,abs_le]
  constructor
  · intro h i
    cases i with
    | inl i => exact (h i).2
    | inr i => exact neg_le.mp (h i).1
  exact fun h i => ⟨neg_le.mp (h (.inr i)),h (.inl i)⟩

/-- Circumscribed finite polytope in any given open neighbourhood.
There is no smoothness or strict convexity requirement. -/
theorem outer (hA : PR.Solid A) (ho : IsOpen B) (hi : A⊆B) :
    ∃ P, PR.Solid P ∧ Polytope P ∧ A⊆P ∧ P⊆B := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  obtain ⟨R,hR⟩ := hA.compact.exists_bound_of_continuousOn e.continuous.continuousOn
  let H := e ⁻¹' closedBall 0 |R|
  have hk : IsCompact H := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hconv : Convex ℝ H := (convex_closedBall _ _).linear_preimage e.toLinearEquiv.toLinearMap
  let W := H \ B
  choose L h hl hr using fun x : W =>
    geometric_hahn_banach_closed_point hA.convex hA.compact.isClosed
      (show x.val∉A from fun hx => x.property.2 (hi hx))
  let F (x : W) := {y | h x < L x y}
  obtain ⟨I,hI⟩ := (hk.diff ho).elim_finite_subcover F
    (fun x => isOpen_lt continuous_const (L x).continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hr _⟩)
  let P := H ∩ cell (fun i : I => L i) (fun i => h i)
  have hp := hk.inter_right (closed (fun i : I => L i) (fun i => h i))
  have ha : A⊆P := by
    intro x hx
    exact ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact (hR x hx).trans (le_abs_self _)),
      fun i => (hl i _ hx).le⟩
  refine ⟨P,⟨hp,hconv.inter (NI.convex ..),
    hA.pos.trans_le (measureReal_mono ha hp.measure_lt_top.ne)⟩,
    intersect (box e (abs_nonneg _)) ⟨I,inferInstance,_,_,rfl⟩,ha,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hz
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hI (show x∈W from ⟨hx.1,hz⟩))
  exact not_lt.mpr (hx.2 ⟨i,hi⟩) hu

theorem approximate (hA : PR.Solid A) (he : 0<ε) :
    ∃ P, PR.Solid P ∧ Polytope P ∧ A⊆P ∧ hausdorffDist A P≤ε := by
  obtain ⟨P,hp,hq,ha,hb⟩ := outer hA isOpen_thickening (self_subset_thickening he A)
  refine ⟨P,hp,hq,ha,hausdorffDist_le_of_mem_dist he.le
    (fun x hx => ⟨x,ha hx,by simpa using he.le⟩) ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_thickening_iff.mp (hb hx)
  exact ⟨y,hy,he.le⟩

def Near (A : Set (Space n)) (U : ℕ → Set (Space n)) :=
  Tendsto (fun j => hausdorffDist A (U j)) atTop (𝓝 0)

theorem sequence (hA : PR.Solid A) :
    ∃ P : ℕ → Set (Space n), (∀ j, PR.Solid (P j) ∧ Polytope (P j) ∧ A⊆P j) ∧ Near A P := by
  choose P hp hq ha hb using fun j : ℕ => approximate hA (show 0<1/((j:ℝ)+1) by positivity)
  exact ⟨P,fun j => ⟨hp j,hq j,ha j⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hausdorffDist_nonneg) hb⟩

end Planar.OQ
