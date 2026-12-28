import TFPolar
import TFSeparate

/-! A supporting linear functional vanishes on the reference and
is nonnegative on all caps. Strict separation of the crossings implies
that its zero set includes at most one cap. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.TF
open MT
variable {I : Set ℝ} {R S X Y w l p : ℝ → ℝ} {a b t x y C θ : ℝ} {n : ℕ}

structure Certificate (I : Set ℝ) (n : ℕ) (p : ℝ → ℝ) : Prop where
  good : Good I n p
  ref : mass I p (fun t => t^n) = 0
  nonneg : ∀ a ∈ insert 0 I, 0 ≤ mass I p (clip n a)
  unique : ∀ a ∈ insert 0 I, ∀ b ∈ insert 0 I,
    mass I p (clip n a) = 0 → mass I p (clip n b) = 0 → a = b

def aligns (I : Set ℝ) (n : ℕ) (w X Y : ℝ → ℝ) :=
  ∀ᵐ t ∂volume.restrict I,
    polarity (T I n w t-X t)*(T I n w t-Y t) = |T I n w t-Y t|

theorem alignment_excludes {Z : ℝ → ℝ} (hd : Dom I) (hy : ContinuousOn Y I)
    (hz : ContinuousOn Z I) (he : aligns I n w X Y) (hf : aligns I n w X Z) (ht : t ∈ I)
    (hl : Y t < T I n w t) (hr : T I n w t < Z t) : False := by
  let G := fun t => max (min (T I n w t-Y t) (Z t-T I n w t)) 0
  have hc := (T_cont I n w).continuousOn (s:=I)
  have hgc : ContinuousOn G I := ((hc.sub hy).inf (hz.sub hc)).sup continuousOn_const
  have hgz : G =ᵐ[volume.restrict I] 0 := by
    filter_upwards [he,hf] with y h₁ h₂
    change max (min (T I n w y - Y y) (Z y - T I n w y)) 0 = 0
    apply max_eq_right
    apply le_of_not_gt
    intro hh
    have hm := lt_min_iff.mp hh
    rw [abs_of_pos hm.1,polarity] at h₁
    rw [abs_of_neg (sub_neg.mpr (sub_pos.mp hm.2)),polarity] at h₂
    by_cases h : 0 ≤ T I n w y - X y
    · rw [if_pos h] at h₂
      linarith only [hm.2,h₂]
    rw [if_neg h] at h₁
    linarith only [hm.1,h₁]
  have he' : G t = 0 := Measure.eqOn_open_of_ae_eq hgz hd.isOpen hgc continuousOn_const ht
  exact (lt_max_of_lt_left (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))).ne he'.symm

namespace Model
variable (h : Model I n w l)
include h

theorem align_unique (ha : a ∈ insert 0 I) (hb : b ∈ insert 0 I)
    (ha' : aligns I n w X (U I n w a)) (hb' : aligns I n w X (U I n w b)) : a = b := by
  rcases lt_trichotomy a b with he|he|he
  · obtain ⟨t,ht,hl,hr⟩ := h.separate ha hb he
    exact (alignment_excludes h.dom (h.fit_U ha).cont (h.fit_U hb).cont ha' hb' ht hl hr).elim
  · exact he
  obtain ⟨t,ht,hl,hr⟩ := h.separate hb ha he
  exact (alignment_excludes h.dom (h.fit_U hb).cont (h.fit_U ha).cont hb' ha' ht hl hr).elim

theorem support (hx : Fit I n X) (C : ℝ) :
    ∃ p, Good I n p ∧ mass I p (fun t => t^n) = 0 ∧
      ∀ Y, Fit I n Y → mass I w Y = 1 →
        C*d I n w l Y-D I n w Y ≤ mass I p Y ∧
        (C*d I n w l Y-D I n w Y = mass I p Y ↔ aligns I n w X Y) := by
  let q := charge I n w X - (fun t => C*(l t*w t))
  let z := mass I q (T I n w)
  let p := q - (fun t => z*w t)
  have hq : Good I n q := (h.charge_good hx).sub (h.good_l.scale C)
  have hw : Good I n w := h.wi
  have hp : Good I n p := hq.sub (hw.scale _)
  have he (Y) (hy : Fit I n Y) (hm : mass I w Y = 1) :
      mass I p Y = mass I q Y-z := by
    rw [mass_sub h.dom hy hq (hw.scale _),mass_scale,hm,mul_one]
  have hr : mass I p (T I n w) = 0 := by rw [he _ h.fit_T h.T_mass]; exact sub_self _
  refine ⟨p,hp,?_,?_⟩
  · unfold T at hr
    rw [mass_div] at hr
    exact (div_eq_zero_iff.mp hr).resolve_right h.J_pos.ne'
  intro Y hy hm
  obtain ⟨hl,ha⟩ := h.exposed hx hy
  have hv : mass I p Y = C*d I n w l Y -
      (mass I (charge I n w X) (T I n w)-mass I (charge I n w X) Y) := by
    rw [he Y hy hm,h.deficit hy]
    unfold z q
    rw [mass_sub h.dom h.fit_T (h.charge_good hx) (h.good_l.scale _),
      mass_sub h.dom hy (h.charge_good hx) (h.good_l.scale _),mass_scale,mass_scale]
    ring
  rw [hv,sub_right_inj,eq_comm]
  exact ⟨sub_le_sub_left hl _,ha⟩

theorem dual (hx : Fit I n X) (hm : mass I w X = 1)
    (hb : ∀ a ∈ insert 0 I, D I n w (U I n w a) ≤ C*d I n w l (U I n w a)) :
    ∃ p, Certificate I n p ∧ mass I p X = C*d I n w l X-D I n w X := by
  obtain ⟨p,hp,hr,he⟩ := h.support hx C
  have hn (a) (ha : a ∈ insert 0 I) : 0 ≤ mass I p (U I n w a) :=
    (sub_nonneg.mpr (hb a ha)).trans (he _ (h.fit_U ha) (h.U_mass ha)).1
  have hi (a) (ha : a ∈ insert 0 I) (hz : mass I p (clip n a) = 0) :
      aligns I n w X (U I n w a) := by
    obtain ⟨hl,hf⟩ := he _ (h.fit_U ha) (h.U_mass ha)
    have hh : mass I p (U I n w a) = 0 := by unfold U; rw [mass_div,hz,zero_div]
    exact hf.mp (le_antisymm hl (hh.le.trans (sub_nonneg.mpr (hb a ha))))
  refine ⟨p,⟨hp,hr,?_,fun a ha b hb' h₁ h₂ =>
    h.align_unique ha hb' (hi a ha h₁) (hi b hb' h₂)⟩,?_⟩
  · intro a ha
    have hl := hn a ha
    unfold U at hl
    rw [mass_div] at hl
    rwa [le_div_iff₀ (h.mass_pos ha),zero_mul] at hl
  exact ((he X hx hm).2.mpr (Eventually.of_forall fun _ => polarity_eq _)).symm

end Model

end Planar.TF
