import PXParallel

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PX
open Dimension KG KL.Plane LP
variable {X P J : Set (Space 2)} {a b : Space 2}
  {A D : Set KG.E} {B L : ℝ → ℝ} {c s d t R p g : ℝ} {e : KG.E ≃L[ℝ] Space 2}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ}
  {w : Ω → ℝ} {U V K : Set (Space 2)} {C : Set KG.E} {ω : Ω}
  {x : Space 2} {z : KG.E} {k : ℝ}

/-- Triangular tests that in the limit select a single oriented normal. -/
def wedge (z : KG.E) (n : ℕ) : Set KG.E :=
  convexHull ℝ {0,(0,(n:ℝ)),(0,-(n:ℝ)),z}

theorem wedge_mem (z : KG.E) (n : ℕ) :
    0 ∈ wedge z n ∧ (0,(n:ℝ)) ∈ wedge z n ∧ (0,-(n:ℝ)) ∈ wedge z n ∧ z ∈ wedge z n := by
  unfold wedge
  exact ⟨subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp),
    subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp)⟩

theorem wedge_body (z : KG.E) (n : ℕ) : KL.Body (wedge z n) :=
  ⟨((finite_singleton z).insert (0,-(n:ℝ)) |>.insert (0,(n:ℝ)) |>.insert 0).isCompact_convexHull,
    convex_convexHull _ _,⟨0,(wedge_mem z n).1⟩⟩

theorem wedge_inc (z : KG.E) (n : ℕ) : wedge 0 n ⊆ wedge z n := by
  apply convexHull_mono
  simp [insert_subset_iff,singleton_subset_iff]

theorem wedge_cover (hc : KL.Body C) (h₀ : 0∈C) (hz : z∈C) (n : ℕ) :
    wedge z n ⊆ wedge 0 n + C := by
  apply convexHull_min _ ((wedge_body 0 n).convex.add hc.convex)
  have h (u : KG.E) (hu : u ∈ wedge 0 n) : u ∈ wedge 0 n + C := ⟨u,hu,0,h₀,add_zero u⟩
  obtain ⟨ha,hb,hd,_⟩ := wedge_mem 0 n
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨h _ ha,h _ hb,h _ hd,0,ha,z,hz,zero_add _⟩

theorem wedge_right (z : KG.E) (n : ℕ) : LP.right (wedge z n) = max z.1 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total 0 z.1 with h|h
    · exact ⟨z,(wedge_mem z n).2.2.2,(max_eq_left h).symm⟩
    exact ⟨0,(wedge_mem z n).1,(max_eq_right h).symm⟩
  have hi : wedge z n ⊆ {x | x.1 ≤ max z.1 0} := by
    apply convexHull_min _ (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear _)
    simp [insert_subset_iff,singleton_subset_iff]
  rintro _ ⟨u,hu,rfl⟩
  exact hi hu

theorem wedge_left (z : KG.E) (n : ℕ) : LP.left (wedge z n) = min z.1 0 := by
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total z.1 0 with h|h
    · exact ⟨z,(wedge_mem z n).2.2.2,(min_eq_left h).symm⟩
    exact ⟨0,(wedge_mem z n).1,(min_eq_right h).symm⟩
  have hi : wedge z n ⊆ {x | min z.1 0 ≤ x.1} := by
    apply convexHull_min _ (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear _)
    simp [insert_subset_iff,singleton_subset_iff]
  rintro _ ⟨u,hu,rfl⟩
  exact hi hu

theorem wedge_roof (z : KG.E) (Y : KG.E →ₗ[ℝ] ℝ) (h : Y=KL.up ∨ Y=KL.down)
    (p : ℝ) : ∀ᶠ n : ℕ in atTop, roof (wedge z n) Y p = (n:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y z-p*z.1))]
    with n hn
  have hi : wedge z n ⊆ {x | Y x-p*x.1 ≤ (n:ℝ)} := by
    apply convexHull_min _ (convex_halfSpace_le (Y-p • LinearMap.fst ℝ ℝ ℝ).isLinear _)
    simp only [insert_subset_iff,singleton_subset_iff,mem_setOf_eq]
    refine ⟨by simp,?_,?_,hn⟩ <;> rcases h with rfl|rfl <;>
      simp [KL.up,KL.down]
  apply IsGreatest.csSup_eq
  constructor
  · rcases h with rfl|rfl
    · exact ⟨_,(wedge_mem z n).2.1,by simp [KL.up]⟩
    exact ⟨_,(wedge_mem z n).2.2.1,by simp [KL.down,KL.up]⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hi hu

end Planar.PX
