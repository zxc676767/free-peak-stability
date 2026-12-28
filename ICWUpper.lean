import ICWResult
import Mathlib.Topology.Semicontinuous
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICW
open Dimension ND NP NJ OP OQ BL HG QC YJ
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {b : ℝ} {x p u v : Space n}

variable {R : Dir n → ℝ}

/-- The mass carried by new contacts tends to zero. The full-measure
regularity set is independent of the moving point. -/
theorem excess_limit (hk : PR.Solid K) (hz : 0∈interior K) (hr : Integrable R (σ n))
    (p : Space n) :
    Tendsto (fun u => ∫ ω in supportMask K u \ supportMask K p, R ω ∂σ n)
      (𝓝 p) (𝓝 0) := by
  have hm (u : Space n) := (mask_compact hz hk u).measurableSet.diff
    (mask_compact hz hk p).measurableSet
  simp_rw [←integral_indicator (hm _)]
  rw [←integral_zero (Dir n) ℝ (μ:=σ n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖R ω‖)
    (Eventually.of_forall fun u => (hr.indicator (hm u)).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_) hr.norm ?_
  · filter_upwards with ω
    by_cases h : ω ∈ supportMask K u \ supportMask K p
    · rw [indicator_of_mem h]
    · rw [indicator_of_not_mem h,norm_zero]
      exact norm_nonneg _
  filter_upwards [mask_ae hk hz] with ω hω
  refine tendsto_const_nhds.congr' ?_
  by_cases he : ω∈supportMask K p
  · filter_upwards with u
    exact (indicator_of_not_mem (show ω∉supportMask K u \ supportMask K p from fun h => h.2 he) R).symm
  have hh : ∀ᶠ u in 𝓝 p, nu K 0 ω u ≠ 1 :=
    (isClosed_eq (nu K 0 ω).continuous continuous_const).isOpen_compl.mem_nhds
      (show nu K 0 ω p ≠ 1 from mt (hω p).mp he)
  filter_upwards [hh] with u hu
  exact (indicator_of_not_mem (show ω∉supportMask K u \ supportMask K p from fun h => hu ((hω u).mpr h.1)) R).symm

/-- Upper semicontinuity holds on the whole ambient space. -/
theorem mass_usc (hk : PR.Solid K) (hz : 0∈interior K) (hr : Integrable R (σ n)) :
    UpperSemicontinuous (fun p => ∫ ω in supportMask K p, max (-R ω) 0 ∂σ n) := by
  intro p a ha
  have ht := (excess_limit hk hz hr.neg.pos_part p).const_add
    (∫ ω in supportMask K p, max (-R ω) 0 ∂σ n)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const ha] with u hu
  erw [←integral_inter_add_diff (mask_compact hz hk p).measurableSet
    (hr.neg.pos_part.integrableOn (s:=supportMask K u))]
  exact lt_of_le_of_lt (add_le_add (setIntegral_mono_set hr.neg.pos_part.integrableOn
    (Eventually.of_forall fun _ => le_max_right _ _)
    (Eventually.of_forall fun _ h => h.2)) le_rfl) hu

/-- Compactness applied to the directed family of closed upper level sets. -/
theorem usc_max {E : Type*} [TopologicalSpace E] {L : Set E} {f : E → ℝ}
    (hk : IsCompact L) (hne : L.Nonempty) (hf : UpperSemicontinuous f) :
    ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  letI : Nonempty L := hne.to_subtype
  let t := fun x : L => f ⁻¹' Ici (f x)
  have hd : Directed (· ⊇ ·) t := by
    intro x y
    rcases le_total (f x) (f y) with h|h
    · exact ⟨y,fun _ hu => h.trans hu,Subset.rfl⟩
    · exact ⟨x,Subset.rfl,fun _ hu => h.trans hu⟩
  have hh : (L ∩ ⋂ x, t x).Nonempty := by
    by_contra he
    obtain ⟨x,hx⟩ := hk.elim_directed_family_closed t
      (fun x => hf.isClosed_preimage _) (not_nonempty_iff_eq_empty.mp he) hd
    exact (show (L ∩ t x).Nonempty from ⟨x,x.2,show f x ≤ f x from le_rfl⟩).ne_empty hx
  obtain ⟨x,hx,h⟩ := hh
  exact ⟨x,hx,fun y hy => mem_iInter.mp h ⟨y,hy⟩⟩

end Planar.ICW
