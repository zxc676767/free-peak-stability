import TFModels

/-! The two sides of the single crossing of each normalized cap and the reference. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

def cap (n : ℕ) (a : ℝ) : ℝ := if a = 0 then 1 else a^n
def plateau (I : Set ℝ) (n : ℕ) (w : ℝ → ℝ) (a : ℝ) :=
  cap n a / mass I w (clip n a)

namespace Model
variable (h : Model I n w l)
include h

theorem cap_pos (ha : a ∈ insert 0 I) : 0 < cap n a := by
  rw [cap]
  split
  · exact zero_lt_one
  next he => exact pow_pos (h.dom.pos _ ((mem_insert_iff.mp ha).resolve_left he)) _

theorem plateau_pos (ha : a ∈ insert 0 I) : 0 < plateau I n w a :=
  div_pos (h.cap_pos ha) (h.mass_pos ha)

theorem T_strict : StrictMonoOn (T I n w) I := by
  intro x hx y _ hxy
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hxy (h.dom.pos _ hx).le h.dim.ne') h.J_pos

theorem clipped_lt (ha : a ∈ I) : mass I w (clip n a) < J I n w := by
  have hp := h.dom.pos _ ha
  obtain ⟨x,hx,hax⟩ := h.dom.lt ha
  apply strict_integral h.dom ((clip_cont n a).continuousOn.mul h.wc)
    ((continuous_id.pow n).continuousOn.mul h.wc) (h.clip_int a) h.pow_int _ hx
  · apply mul_lt_mul_of_pos_right _ (h.wp _ hx)
    rw [clip,if_neg hp.ne']
    exact (min_le_right _ _).trans_lt (pow_lt_pow_left₀ hax hp.le h.dim.ne')
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (h.wp _ ht).le
  rw [clip,if_neg hp.ne']
  exact min_le_left _ _

theorem plateau_eq (ha : a ∈ insert 0 I) (_ht : t ∈ I) (he : a ≤ t) :
    U I n w a t = plateau I n w a := by
  rw [U,plateau,clip,cap]
  split
  · rfl
  next hn =>
    have hp := h.dom.pos _ ((mem_insert_iff.mp ha).resolve_left hn)
    rw [min_eq_right (pow_le_pow_left₀ hp.le he n)]

theorem left_side (ha : a ∈ I) (ht : t ∈ I) (he : t ≤ a) :
    T I n w t < U I n w a t ∧ T I n w t < plateau I n w a := by
  have hp := h.dom.pos _ ha
  have hp' := h.dom.pos _ ht
  have hl := h.clipped_lt ha
  have hm := h.mass_pos (mem_insert_of_mem 0 ha)
  rw [T,U,plateau,clip,cap,if_neg hp.ne',if_neg hp.ne',min_eq_left
    (pow_le_pow_left₀ hp'.le he n)]
  have hh := div_lt_div_of_pos_left (pow_pos hp' n) hm hl
  exact ⟨hh,hh.trans_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp'.le he n) hm.le)⟩

theorem above (ha : a ∈ insert 0 I) (ht : t ∈ I) :
    U I n w a t < T I n w t ↔ plateau I n w a < T I n w t := by
  rcases le_or_gt a t with he|he
  · rw [h.plateau_eq ha ht he]
  have hi := (mem_insert_iff.mp ha).resolve_left ((h.dom.pos _ ht).trans he).ne'
  obtain ⟨h₁,h₂⟩ := h.left_side hi ht he.le
  exact iff_of_false (not_lt.mpr h₁.le) (not_lt.mpr h₂.le)

theorem under (ha : a ∈ insert 0 I) (ht : t ∈ I) :
    T I n w t < U I n w a t ↔ T I n w t < plateau I n w a := by
  rcases le_or_gt a t with he|he
  · rw [h.plateau_eq ha ht he]
  have hi := (mem_insert_iff.mp ha).resolve_left ((h.dom.pos _ ht).trans he).ne'
  obtain ⟨h₁,h₂⟩ := h.left_side hi ht he.le
  exact iff_of_true h₁ h₂

theorem start (ha : a ∈ insert 0 I) : ∃ t ∈ I, T I n w t < plateau I n w a := by
  have hz : T I n w 0 < plateau I n w a := by
    rw [T,zero_pow h.dim.ne',zero_div]; exact h.plateau_pos ha
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), T I n w t < plateau I n w a :=
    mem_nhdsWithin_of_mem_nhds ((T_cont I n w).continuousAt.eventually (gt_mem_nhds hz))
  obtain ⟨u,hu⟩ := h.dom.nonempty
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), t < u :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h.dom.pos _ hu))
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := ((hl.and hp).and self_mem_nhdsWithin).exists
  exact ⟨t,h.dom.lower hu ht h₁.le,h₂⟩

theorem beyond (ha : a ∈ insert 0 I) : ∃ t ∈ I, plateau I n w a < T I n w t := by
  by_contra! hn
  obtain ⟨x,hx,h₁⟩ := h.start ha
  have hp : ∀ t ∈ I, T I n w t * w t ≤ U I n w a t * w t := by
    intro t ht
    exact mul_le_mul_of_nonneg_right (not_lt.mp fun e =>
      not_lt.mpr (hn t ht) ((h.above ha ht).mp e)) (h.wp _ ht).le
  have hl : mass I w (T I n w) < mass I w (U I n w a) :=
    strict_integral h.dom ((T_cont I n w).continuousOn.mul h.wc)
      ((U_cont I n w a).continuousOn.mul h.wc) h.T_int (h.U_int a) hp hx
      (mul_lt_mul_of_pos_right ((h.under ha hx).mpr h₁) (h.wp _ hx))
  rw [h.T_mass,h.U_mass ha] at hl
  exact lt_irrefl _ hl

theorem cross (ha : a ∈ insert 0 I) : ∃ t ∈ I, T I n w t = plateau I n w a := by
  obtain ⟨x,hx,h₁⟩ := h.start ha
  obtain ⟨y,hy,h₂⟩ := h.beyond ha
  exact h.dom.convex.isPreconnected.intermediate_value hx hy (T_cont I n w).continuousOn
    ⟨h₁.le,h₂.le⟩

end Model

end Planar.TF
