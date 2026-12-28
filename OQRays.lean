import OQExact
import NPSequence

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OQ
open Dimension NI ND ON
variable {n : ℕ} {A B C D K : Set (Space n)} {s t r u v a b ε : ℝ}
  {U V : ℕ → Set (Space n)} {δ : ℕ → ℝ}

open NP NJ
variable {z : Space n} {p : Dual n}

theorem Near.normals [Nontrivial (Space n)] (h : Near K U)
    (hk : PR.Solid K) (hu : ∀ j, PR.Solid (U j)) (hz : z∈interior K) :
    (∀ᵐ ω ∂σ n, Tendsto (fun j => nu (U j) z ω) atTop (𝓝 (nu K z ω))) ∧
    ∃ M>0, (∀ᵐ ω ∂σ n, ‖nu K z ω‖≤M) ∧
      ∀ᶠ j in atTop, ∀ᵐ ω ∂σ n, ‖nu (U j) z ω‖≤M := by
  let J := prof hk hz
  let H := fun j => if hj : z∈interior (U j) then prof (hu j) hj else J
  have hi : ∀ᶠ j in atTop, z∈interior (U j) :=
    (MD.inside hk.compact hk.nonempty hu h isCompact_singleton (singleton_subset_iff.mpr hz)).mono
      fun _ hj => hj (mem_singleton z)
  have hh : LD.closeTo J H := by
    refine Tendsto.congr' ?_ h
    filter_upwards [hi] with j hj
    unfold H
    rw [dif_pos hj]
    change hausdorffDist K (U j) = hausdorffDist (center K z) (center (U j) z)
    rw [center_eq,center_eq,hausdorffDist_image (isometry_add_left _)]
  have he : ∀ᶠ j in atTop, nu (U j) z=LD.normal (H j) := by
    filter_upwards [hi] with j hj
    funext ω
    unfold nu H
    rw [dif_pos hj,dif_pos (And.intro (hu j) hj)]
  have he' : nu K z=LD.normal J := by
    funext ω
    rw [nu,dif_pos (And.intro hk hz)]
  rw [he']
  constructor
  · filter_upwards [LD.normal_ae J,LD.close_radial hh,ae_all_iff.mpr (fun j => LD.normal_ae (H j))]
      with ω hω hr hj
    exact (LD.contact_tendsto hh hr (fun j => (hj j).1) hω.2).congr'
      (he.mono fun j hj => congrFun hj.symm ω)
  obtain ⟨M,hM,hb⟩ := LD.profile_bound J
  obtain ⟨_,hh'⟩ := (hb (fun _ => J) (by simp [LD.closeTo])).exists
  refine ⟨M,hM,?_,?_⟩
  · filter_upwards [hh',LD.normal_ae J] with ω h₁ h₂
    exact h₁.2 _ h₂.1
  filter_upwards [hb H hh,he] with j h₁ h₂
  rw [h₂]
  filter_upwards [h₁,LD.normal_ae (H j)] with ω hw hω
  exact hw.2 _ hω.1

theorem nu_meas (K : Set (Space n)) (z : Space n) : AEMeasurable (nu K z) (σ n) := by
  change AEMeasurable (fun ω => nu K z ω) _
  by_cases h : PR.Solid K ∧ z∈interior K
  · simp only [nu,dif_pos h]
    exact norm_meas _
  simp only [nu,dif_neg h]
  exact aemeasurable_const

theorem support_err (ha : PR.Solid A) (hb : PR.Solid B)
    (he : hausdorffDist A B<ε) (p : Dual n) :
    supVal A p-supVal B p ≤ ‖p‖*ε := by
  obtain ⟨x,hx,hv,_⟩ := sup_bound ha p
  have hh := hausdorffEdist_ne_top_of_nonempty_of_bounded ha.nonempty hb.nonempty
    ha.compact.isBounded hb.compact.isBounded
  obtain ⟨y,hy,hd⟩ := exists_dist_lt_of_hausdorffDist_lt hx he hh
  rw [hv]
  apply (sub_le_sub_left (sup_mem hb hy p) _).trans
  rw [←map_sub]
  rw [dist_eq_norm] at hd
  exact (le_abs_self _).trans ((p.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)))

theorem support_near (ha : PR.Solid A) (hb : PR.Solid B) (p : Dual n) :
    |supVal A p-supVal B p|≤‖p‖*hausdorffDist A B := by
  have ht : Tendsto id (𝓝[>] (hausdorffDist A B)) (𝓝 (hausdorffDist A B)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ht.const_mul ‖p‖) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact abs_sub_le_iff.mpr ⟨support_err ha hb hs p,
    support_err hb ha (by rw [hausdorffDist_comm]; exact hs) p⟩

end Planar.OQ
