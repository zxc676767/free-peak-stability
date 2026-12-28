import TCWitness
import TCLayer

/-! The indicator-cut upper estimate for any antitone likelihood and the normalized truncations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {f g X w l : ℝ → ℝ} {a c t u x y z C : ℝ} {n : ℕ}

namespace Model
variable (h : Model I n w l)
include h

theorem ratio_cut (hx : Fit I n X) (hm : mass I w X = 1)
    (hn : ∀ t ∈ I, 0 ≤ X t) (hd : AntitoneOn (fun t => X t / T I n w t) I)
    (hc : ∀ z ∈ I, headMass I n w z * (1-headMass I n w z) ≤ C * tailCost I n w l z) :
    D I n w X ≤ C * d I n w l X := by
  let p := charge I n w X
  let q := fun t => T I n w t*p t
  let G := fun t => X t/T I n w t
  have hp := h.charge_good hx
  have hi : IntegrableOn q I := h.fit_T.integrable h.dom hp
  have ht (t) (ht : t ∈ I) : 0 < T I n w t :=
    div_pos (pow_pos (h.dom.pos _ ht) n) h.J_pos
  obtain ⟨hj,he⟩ := h.pairing_eval hp hx hm C
  have hG : ContinuousOn G I := hx.cont.div h.fit_T.cont (fun t ht' => (ht _ ht').ne')
  have e : (fun t => G t * dualCut I n w l q C t) =ᵐ[volume.restrict I] pairing I n w l p X C :=
    (ae_restrict_mem h.dom.isOpen.measurableSet).mono fun _ ht' => h.pairing_eq p X C ht'
  have hl := layer_nonpos h.dom hG (fun _ ht' => div_nonneg (hn _ ht') (ht _ ht').le) hd
    (h.dualCut_int hi C) (hj.integrable.congr e.symm) (h.dualCut_zero hi C)
    (fun _ hz => h.dualCut_bound hi (fun _ ht' => h.polar_bound X ht') hc hz)
  rw [integral_congr_ae e,he,h.exposed_eq hx] at hl
  exact sub_nonpos.mp hl

theorem U_antitone (ha : a ∈ insert 0 I) :
    AntitoneOn (fun t => U I n w a t/T I n w t) I := by
  intro x hx y hy hxy
  have hp := h.dom.pos x hx
  have hq := h.dom.pos y hy
  dsimp only
  rcases mem_insert_iff.mp ha with rfl|ha'
  · have hu : U I n w 0 y = U I n w 0 x := by simp [U,clip]
    rw [hu]
    exact div_le_div_of_nonneg_left
      (div_pos (h.clip_pos ha hx) (h.mass_pos ha)).le
      (div_pos (pow_pos hp n) h.J_pos) (h.T_strict.monotoneOn hx hy hxy)
  rw [h.U_ratio ha' hx,h.U_ratio ha' hy]
  have ha₀ := h.dom.pos _ ha'
  exact div_le_div_of_nonneg_right (min_le_min le_rfl
    (pow_le_pow_left₀ (div_nonneg ha₀.le hq.le)
      (div_le_div_of_nonneg_left ha₀.le hp hxy) n)) (h.F_pos ha').le

theorem quotient_cut (ha : a ∈ insert 0 I)
    (hc : ∀ z ∈ I, headMass I n w z * (1-headMass I n w z) ≤ C * tailCost I n w l z) :
    quotient I n w l a ≤ C := by
  apply (div_le_iff₀ (h.d_pos ha)).mpr
  exact h.ratio_cut (h.fit_U ha) (h.U_mass ha)
    (fun _ ht => div_nonneg (h.clip_pos ha ht).le (h.mass_pos ha).le)
    (h.U_antitone ha) hc

theorem select_cut (ha : a ∈ insert 0 I) (hc : c < quotient I n w l a) :
    ∃ z ∈ I, c * tailCost I n w l z < headMass I n w z * (1-headMass I n w z) := by
  by_contra! h'
  exact not_le.mpr hc (h.quotient_cut ha h')

end Model

end Planar.TF

