import CXChords
import CXRatio
import CXBOrder
import CXBPattern
import CXDensity

/-! Choosing a version at the jump and proving both stop-loss inequalities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.CX
open Ref
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}
variable {n : ℕ} {s c d : ℝ} {F : ℝ → ℝ}

variable {D E : ℝ → ℝ}

theorem Balanced.replace (h : Balanced E) (he : D =ᵐ[volume] E) : Balanced D := by
  have h1 : (fun t => D t*t) =ᵐ[volume] (fun t => E t*t) := by
    filter_upwards [he] with t ht
    rw [ht]
  exact ⟨h.int.congr he.symm,h.mom.congr h1.symm,(integral_congr_ae he).trans h.mass,
     (integral_congr_ae h1).trans h.mean⟩

theorem test_eq (he : D =ᵐ[volume] E) (w : ℝ → ℝ) :
    (∫ t, D t * w t) = ∫ t, E t * w t := by
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

def Costs (E : ℝ → ℝ) (d : ℝ) :=
  (∀ u : ℝ, 0 ≤ (∫ t,E t * cut u t) ∧ 0 ≤ (∫ t,E t * max (t-u) 0)) ∧
  (0 < d → 0 < (∫ t,E t * cut d t) ∧ 0 < (∫ t,E t * max (t-d) 0))

theorem costs_of_rep (h : Balanced E) (hd : 0 ≤ d)
    (hl : ∀ t < d, 0 ≤ E t) (hp : ∀ t ∈ Ioo (0:ℝ) d, 0 < E t)
    (hr : Rep E F s c d n) (ha : Arc s F) (hn : 0 < n) (hc : 0 < c) : Costs E d := by
  let D := fun t => if t = d then (0:ℝ) else E t
  have he : D =ᵐ[volume] E := by
    filter_upwards [ae_ne_real d] with t ht
    exact if_neg ht
  have hb := h.replace he
  have hh : Rep D F s c d n := by
    intro t ht
    rw [show D t = E t from if_neg ht.ne']
    exact hr t ht
  have hl' (t : ℝ) (ht : t < d) : 0 ≤ D t := (hl t ht).trans_eq (if_neg ht.ne).symm
  have hp' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) d) : 0 < D t :=
    (hp t ht).trans_eq (if_neg ht.2.ne).symm
  rcases hb.pattern hd hl' hp' (hh.middle ha hn hc hd) (hh.tail ha hn hc hd)
    (by simp [D]) with ⟨hd0,he0⟩|⟨a,b,had,hpatt⟩
  · have hz := he.symm.trans he0
    refine ⟨fun u => ?_,fun hd' => (hd'.ne hd0.symm).elim⟩
    rw [test_eq hz (cut u),test_eq hz (fun t => max (t-u) 0)]
    simp
  · constructor
    · intro u
      rw [← test_eq he (cut u),← test_eq he (fun t => max (t-u) 0)]
      exact ⟨hb.cut_nonneg hpatt u,hb.call_nonneg hpatt u⟩
    · intro hd'
      rw [← test_eq he (cut d),← test_eq he (fun t => max (t-d) 0)]
      exact ⟨hb.cut_pos hpatt hd' had hp',hb.call_pos hpatt hd' had hp'⟩

theorem shifted_mean (hi : Integrable X μ) (d : ℝ) :
    (∫ x, X x+d ∂μ) = (∫ x,X x ∂μ)+d := by
  rw [integral_add hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]

theorem Match.costs (h : Match μ X ν Y F n s c) (hi : Integrable X μ) (hj : Integrable Y ν)
    (hd : 0 ≤ d) (he : (∫ x,X x ∂μ)+d = ∫ y,Y y ∂ν) :
    Costs (fun t => p ν Y t - p μ (fun x => X x+d) t) d := by
  have hb := balanced (h.xm.add measurable_const) h.ym (hi.add (integrable_const d)) hj
    ((shifted_mean hi d).trans he)
  have hl (t : ℝ) (ht : t < d) : p μ (fun x => X x+d) t = 0 := by
    have h1 : p μ X (t-d) = 0 := p_zero h.xn (sub_neg.mpr ht)
    have h2 := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
    rw [p,tilt_shift,h2,mul_zero,mul_zero]
  let B := (Real.exp d)^(1/(n:ℝ))
  have hb' : 0 < B := Real.rpow_pos_of_pos (Real.exp_pos _) _
  refine costs_of_rep hb hd ?_ ?_ ?_ (h.arc.mul hb') h.npos h.scale
  · intro t ht
    rw [hl t ht,sub_zero]
    exact p_nonneg _ _ _
  · intro t ht
    rw [hl t ht.2,sub_zero]
    exact h.positive _ ht.1
  · intro t ht
    simp only [p]
    rw [tilt_shift,h.model t (hd.trans_lt ht),h.orig (t-d) (sub_pos.mpr ht),
      mul_pow B,show B^n = Real.exp d from rroot (Real.exp_pos d).le h.npos,← mul_sub,
      ← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end Planar.CX
