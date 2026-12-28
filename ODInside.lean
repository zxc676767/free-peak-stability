import ODVary
import OCEnvelope
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OD
open Dimension NP NJ KY LD LY
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {X Y : Set (Space 2)} {p : Dual 2} {x : Space 2} {r t : ℝ}

theorem solid (J : Profile₂) : PR.Solid J.body := by
  refine ⟨J.hk,J.hc,ENNReal.toReal_pos ?_ J.hk.measure_lt_top.ne⟩
  exact ne_of_gt ((isOpen_interior.measure_pos volume ⟨0,J.hi⟩).trans_le
    (measure_mono interior_subset))

theorem pos_support (J : Profile₂) (hp : p≠0) : 0<supVal J.body p := by
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp J.hi)
  by_contra! h
  apply hp
  ext v
  have hm (v : Space 2) : p v ≤ 0 := by
    let a := r/(‖v‖+1)
    have ha : 0<a := by unfold a; positivity
    have hv : a • v ∈ J.body := by
      apply hh
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      unfold a
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    have hi := (sup_mem (solid J) hv p).trans h
    rw [map_smul,smul_eq_mul] at hi
    exact nonpos_of_mul_nonpos_right hi ha
  exact le_antisymm (hm v) (by simpa using hm (-v))

theorem normalized (J : Profile₂) (hp : p≠0) :
    ∃ a : ℝ, 0<a ∧ a • p ∈ bodyPolar J.body ∧ supVal J.body (a • p)=1 := by
  have hv := pos_support J hp
  have ha := inv_pos.mpr hv
  have he := (OC.sup_smul (solid J) p ha).trans (inv_mul_cancel₀ hv.ne')
  exact ⟨_,ha,fun _ hx => (sup_mem (solid J) hx _).trans_eq he,he⟩

theorem inside (h : PR.Solid X) (J : Profile₂)
    (hp : ∀ p∈bodyPolar J.body, supVal J.body p=1 → 0<supVal X p) :
    0∈interior X := by
  by_contra ht
  obtain ⟨g,hg⟩ := geometric_hahn_banach_open_point h.convex.interior isOpen_interior ht
  obtain ⟨x,hx⟩ := h.interior_nonempty
  have hn : g≠0 := by intro he; have hh := hg x hx; simp [he] at hh
  have hi : interior X ⊆ {y | g y ≤ g 0} := fun y hy => (hg y hy).le
  have hu := closure_minimal hi (isClosed_le g.continuous continuous_const)
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.interior_nonempty] at hu
  obtain ⟨a,ha,hm,he⟩ := normalized J hn
  obtain ⟨y,hy,hs,_⟩ := sup_bound h g
  have hb := hp _ hm he
  rw [OC.sup_smul h g ha,hs] at hb
  have hl : g y ≤ g 0 := hu (subset_closure hy)
  rw [map_zero] at hl
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hl) hb

end Planar.OD
