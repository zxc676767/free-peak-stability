import TFCross

/-! Different truncations lie on strictly opposite sides of the
reference at some point of the open interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem clip_compare (ha : a ∈ insert 0 I) (hb : b ∈ I) (hab : a < b) (ht : t ∈ I) :
    cap n a * clip n b t ≤ cap n b * clip n a t := by
  have hp := h.dom.pos _ hb
  have ht' := h.dom.pos _ ht
  rw [cap,cap,clip,clip,if_neg hp.ne',if_neg hp.ne']
  rcases mem_insert_iff.mp ha with rfl|ha
  · simp
  have h₁ := h.dom.pos _ ha
  have h₂ := pow_le_pow_left₀ h₁.le hab.le n
  rw [if_neg h₁.ne',if_neg h₁.ne']
  rcases le_total t a with hl|hl
  · rw [min_eq_left (pow_le_pow_left₀ ht'.le hl n)]
    exact mul_le_mul h₂ (min_le_left _ _) (le_min (by positivity) (by positivity)) (by positivity)
  rw [min_eq_right (pow_le_pow_left₀ h₁.le hl n),mul_comm _ (a^n)]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

theorem clip_strict (ha : a ∈ insert 0 I) (hb : b ∈ I) (hab : a < b) :
    ∃ t ∈ I, cap n a * clip n b t < cap n b * clip n a t := by
  have hp := h.dom.pos _ hb
  rcases mem_insert_iff.mp ha with rfl|ha
  · refine ⟨b/2,h.dom.lower hb (by positivity) (by linarith),?_⟩
    simp only [cap,clip,if_neg hp.ne',↓reduceIte,one_mul,mul_one]
    exact (min_le_left _ _).trans_lt
      (pow_lt_pow_left₀ (by linarith : b/2 < b) (by positivity) h.dim.ne')
  have h₁ := h.dom.pos _ ha
  refine ⟨a,ha,?_⟩
  simp only [cap,clip,if_neg hp.ne',if_neg h₁.ne',min_self]
  have hlt := pow_lt_pow_left₀ hab h₁.le h.dim.ne'
  rw [min_eq_left hlt.le]
  exact mul_lt_mul_of_pos_right hlt (by positivity)

theorem plateau_strict : StrictMonoOn (plateau I n w) (insert 0 I) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := by
    rcases mem_insert_iff.mp ha with rfl|ha
    · exact le_rfl
    exact (h.dom.pos _ ha).le
  have hb' := (mem_insert_iff.mp hb).resolve_left (ha'.trans_lt hab).ne'
  obtain ⟨x,hx,hx'⟩ := h.clip_strict ha hb' hab
  have hlt := strict_integral h.dom
    (continuousOn_const.mul ((clip_cont n b).continuousOn.mul h.wc))
    (continuousOn_const.mul ((clip_cont n a).continuousOn.mul h.wc))
    ((h.clip_int b).const_mul (cap n a)) ((h.clip_int a).const_mul (cap n b))
    (fun t ht => by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.clip_compare ha hb' hab ht) (h.wp _ ht).le) hx
    (by rw [← mul_assoc,← mul_assoc]; exact mul_lt_mul_of_pos_right hx' (h.wp _ hx))
  rw [integral_const_mul,integral_const_mul] at hlt
  exact (div_lt_div_iff₀ (h.mass_pos ha) (h.mass_pos hb)).mpr hlt

theorem separate (ha : a ∈ insert 0 I) (hb : b ∈ insert 0 I) (hab : a < b) :
    ∃ t ∈ I, U I n w a t < T I n w t ∧ T I n w t < U I n w b t := by
  have hl := h.plateau_strict ha hb hab
  obtain ⟨x,hx,hx'⟩ := h.cross ha
  obtain ⟨y,hy,hy'⟩ := h.cross hb
  obtain ⟨z,hz,hz'⟩ := exists_between hl
  obtain ⟨t,ht,he⟩ := h.dom.convex.isPreconnected.intermediate_value hx hy
    (T_cont I n w).continuousOn (show z ∈ Icc _ _ by rw [hx',hy']; exact ⟨hz.le,hz'.le⟩)
  exact ⟨t,ht,(h.above ha ht).mpr (by rwa [he]),(h.under hb ht).mpr (by rwa [he])⟩

end Model

end Planar.TF
