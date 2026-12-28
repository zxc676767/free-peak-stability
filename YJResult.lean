import YJMin
import YJPrimal
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YJ
open Dimension ND NP NJ OP OQ BL HG QC YH
variable {n : ℕ} {K : Set (Space n)} {S H : ℕ → Set (Space n)} {d : ℕ → ℝ}
  {F : Dir n → ℝ} {s b c : ℝ} {x : Space n}

theorem joint_iff (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    {W : Dir n → ℝ} (hW : Integrable W (σ n)) (hm : (∫ ω, W ω ∂σ n)=0)
    (hc : c∈Ioo (-1:ℝ) 1) (hb : Balance n s c (posMass K F b x) (negMass K F b x)) :
    loss n s (σ n) (residual K F b x) W = joint s K F ↔
       fitScore s K F b x = joint s K F ∧
       (∀ᵐ ω ∂σ n, W ω = profile n s c (residual K F b x ω)) := by
  have h₁ := joint_le h hs b x
  have h₂ : fitScore s K F b x ≤ _ := constrained h.pos hs (residual_int h b x) hW hm
  rw [←optimal_iff h.pos hs (residual_int h b x) hW hm hc hb]
  change _ ↔ _ ∧ _ = fitScore s K F b x
  exact ⟨fun he => ⟨le_antisymm (h₂.trans_eq he) h₁,
    le_antisymm (he.trans_le h₁) h₂⟩,fun ⟨hx,he⟩ => he.trans hx⟩

variable [Nontrivial (Space n)]

theorem exact_min (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s) :
    IsLeast {v : ℝ | ∃ b x W, Integrable W (σ n) ∧ (∫ ω, W ω ∂σ n)=0 ∧
      v=loss n s (σ n) (residual K F b x) W} (joint s K F) := by
  constructor
  · obtain ⟨b,x,he⟩ := attained h hs
    obtain ⟨c,hc,hb⟩ := balance_exists h.pos hs (plus_nn (σ n) (residual K F b x))
      (minus_nn (σ n) (residual K F b x))
    obtain ⟨hi,hm,hv⟩ := realize h.pos hs (residual_int h b x) hc hb
    exact ⟨b,x,_,hi,hm,(hv.trans he).symm⟩
  rintro _ ⟨b,x,W,hi,hm,rfl⟩
  exact (joint_le h hs b x).trans (constrained h.pos hs (residual_int h b x) hi hm)

theorem gap_iff (h : Motion K S H d F) (hs : 0<1+(n:ℝ)*s)
    (h₀ : (∫ ω, power K ω*F ω ∂σ n)=0) :
    QC.best K F * price n s 0 < joint s K F ↔ ¬ ∃ x, QC.best K F = QC.cost K F 0 x := by
  have hp := price_pos h.pos hs zero_mem
  constructor
  · rintro ht ⟨x,hx⟩
    have hu := diff_mass h 0 x
    rw [h₀,mul_zero,sub_zero,sub_eq_zero] at hu
    have hq := ht.trans_le (joint_le h hs 0 x)
    rw [hx,←sum_mass h,fitScore,posMass,negMass] at hq
    exact ((score_gap h.pos hs (plus_nn _ _) (minus_nn _ _)).mp hq) hu
  intro he
  obtain ⟨b,x,hv⟩ := attained h hs
  rw [←hv]
  rcases eq_or_ne b 0 with ht|ht
  · subst b
    exact (mul_lt_mul_of_pos_right ((h.best_le 0 x).lt_of_ne
      (fun hx => he ⟨x,hx⟩)) hp).trans_le (fit_lower h hs 0 x)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h.best_le b x) hp.le) ?_
  rw [←sum_mass h,fitScore,posMass,negMass]
  apply (score_gap h.pos hs (plus_nn _ _) (minus_nn _ _)).mpr
  intro hx
  have hu := diff_mass h b x
  rw [h₀,show posMass K F b x=negMass K F b x from hx,sub_self,zero_sub] at hu
  exact (mul_ne_zero (mul_ne_zero h.body.pos.ne'
    (Nat.cast_ne_zero.mpr h.pos.ne')) ht) (neg_eq_zero.mp hu.symm)

end Planar.YJ
