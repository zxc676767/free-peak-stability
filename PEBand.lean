import PEAffine
import PAImage
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

/-- On a common spatial ball, one-homogeneity and compact convergence give
a uniform bound proportional to the norm of the testing covector. -/
theorem Sweep.uniform (h : Sweep b U) (R : ℝ) :
    ∃ M>0, ∀ᶠ j in atTop, ∀ x∈closedBall 0 R, ∀ p, |b j p x|≤M*‖p‖ := by
  obtain ⟨M,hM,hb⟩ := h.compact_bound (isCompact_sphere 0 1) (isCompact_closedBall 0 R)
  refine ⟨M,hM,?_⟩
  filter_upwards [hb] with j hj
  intro x hx p
  by_cases hp : p=0
  · subst p
    have he := h.hom j 0 2 (by norm_num) x
    rw [smul_zero] at he
    simp [show b j 0 x=0 by linarith only [he]]
  have hn := norm_pos_iff.mpr hp
  have hu : ‖p‖⁻¹ • p∈sphere (0 : Dual 2) 1 := by
    rw [mem_sphere,dist_zero_right]
    erw [norm_smul (‖p‖⁻¹:ℝ) p,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hv := hj _ hu x hx
  rw [h.hom j p _ (inv_pos.mpr hn),abs_mul,abs_of_pos (inv_pos.mpr hn),
    inv_mul_le_iff₀ hn,mul_comm] at hv
  exact hv

theorem Sweep.sandwich (h : Sweep b U) (hg : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M>0, ∀ᶠ j in atTop,
      OD.slice (G j) (δ j) (fun p => -M*‖p‖) ⊆ slice (G j) (δ j) (b j) ∧
      slice (G j) (δ j) (b j) ⊆ OD.slice (G j) (δ j) (fun p => M*‖p‖) := by
  obtain ⟨_,_,R,_,hr⟩ := h.vary hg hd ht
  obtain ⟨r,_,hb⟩ := close_bounded hg
  obtain ⟨M,hM,hu⟩ := h.uniform (max r R)
  refine ⟨M,hM,?_⟩
  filter_upwards [hr,hb,hu] with j hj hk hh
  obtain ⟨J,he,_,hv⟩ := hj
  constructor
  · intro x hx p
    have hm : x∈(G j).body := by
      apply NL.from_ht (OD.solid _)
      intro q
      exact (hx q).trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (hd j).le
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (norm_nonneg _))))
    have hl := (abs_le.mp (hh x (mem_closedBall_zero_iff.mpr ((hk x hm).trans (le_max_left _ _))) p)).1
    rw [← neg_mul] at hl
    exact (hx p).trans (add_le_add_left (mul_le_mul_of_nonneg_left hl (hd j).le) _)
  intro x hx p
  have hm := hv (he.symm ▸ hx)
  have hl := (abs_le.mp (hh x (closedBall_subset_closedBall (le_max_right _ _) hm) p)).2
  exact (hx p).trans (add_le_add_left (mul_le_mul_of_nonneg_left hl (hd j).le) _)

theorem norm_sweep (M : ℝ) :
    OD.Sweep (fun _ p => M*‖p‖) (fun p => M*‖p‖) := by
  refine ⟨fun _ => continuous_const.mul continuous_norm,?_,?_⟩
  · intro j p r hr
    change M*‖r • p‖=r*(M*‖p‖)
    erw [norm_smul r p,Real.norm_eq_abs,abs_of_pos hr]
    ring
  exact fun _ _ _ _ hp => hp.norm.const_mul _

open PA
variable {l d Δ : ℕ → ℝ} {l₀ d₀ : ℝ} {x : ℕ → Space 2} {x₀ : Space 2}

theorem fit_control (hg : closeTo K G) (ha : Sweep b V)
    (hd : ∀ j, 0 < Δ j) (ht : Tendsto Δ atTop (𝓝 0))
    (hl : Tendsto l atTop (𝓝 l₀)) (hd' : Tendsto d atTop (𝓝 d₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (ξ : Space 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ D ≥ C, ∀ q : ℝ, 0 < q →
      0 < 1+Δ j*(l j+d j/q) →
      Band (G j) (width (Δ j) D q)
        (imageLevel G Δ (fun i => l i+d i/q)
          (fun i => q⁻¹ • ξ-(l i+d i/q) • x i) b j) := by
  obtain ⟨M,_,hm⟩ := ha.sandwich hg hd ht
  obtain ⟨A,hA,ha'⟩ := PA.fit_control hg (norm_sweep (-M)) hd ht hl hd' hx ξ
  obtain ⟨B,_,hb'⟩ := PA.fit_control hg (norm_sweep M) hd ht hl hd' hx ξ
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [hm,ha',hb'] with j hj h₁ h₂
  intro D hD q hq hp
  have hu := h₂ D ((le_max_right _ _).trans hD) q hq hp
  have hv := h₁ D ((le_max_left _ _).trans hD) q hq hp
  exact ⟨(image_mono hj.2).trans hu.1,fun h => (hv.2 h).trans (image_mono hj.1)⟩

end Planar.PE
