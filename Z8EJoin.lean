import Z8EEnd
import Z8EOrdered
noncomputable section
open Set
namespace Planar.Z8E
set_option maxHeartbeats 800000

variable {K l h d a b x y z c p q w t r m : ℝ} {n : ℕ}



open QC MeasureTheory Filter

/-- The right-continuous convolved density is g, the law of Y is μ.
The value g(t) uses the strict tail of the signed measure, even at
an atom of the original law. -/
def Forward (b w m t y : ℝ) : Prop :=
  ∃ (μ : Measure ℝ) (g x : ℝ), IsProbabilityMeasure μ ∧
    Integrable (fun s => s^2) μ ∧ (∫ s, s^2 ∂μ) = b+2*w^2 ∧
    Integrable (regular t) μ ∧ g ≤ m ∧ Covariance (1-b) t x ∧
    y ≤ x+w*(g-∫ s, regular t s ∂μ)+Phi t-Phi (t/Real.sqrt b)

/-- ν is the joint law of an ordered pair from the Jordan parts
of the reflected correction, each normalized by its mass m. -/
def Reverse (b w m t y : ℝ) : Prop :=
  ∃ (ν : Measure (ℝ × ℝ)) (x : ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ z ∂ν, z.1 ≤ z.2) ∧ Covariance (1-b) t x ∧
    y ≤ x+w*(m*∫ z, slope t z.2-slope t z.1 ∂ν)+Phi t-Phi (t/Real.sqrt b)

theorem Forward.identity (h : Forward b w m t y) (hw : w^2 ≤ 1/2) :
    Identity b w m t y := by
  obtain ⟨μ,g,x,hp,h₂,he,hi,hg,hx,hy⟩ := h
  letI := hp
  refine ⟨x,_,hx,⟨?_,?_⟩,hy⟩
  · exact (sub_le_self _ (integral_nonneg (regular_nn t))).trans hg
  intro hd _
  exact Or.inr (sub_le_sub hg (regular_integral μ h₂ (by linarith only [he,hd,hw]) hi))

theorem Reverse.identity (h : Reverse b w m t y) (hm : 0 ≤ m) :
    Identity b w m t y := by
  obtain ⟨ν,x,hp,ho,hx,hy⟩ := h
  letI := hp
  have hh := ordered_integral ν ho t
  refine ⟨x,_,hx,⟨?_,?_⟩,hy⟩
  · exact mul_le_of_le_one_right hm (hh.trans (jump_unit (abs_nonneg _)))
  intro _ ht
  left
  rw [mul_comm (0.8:ℝ)]
  exact mul_le_mul_of_nonneg_left (hh.trans (jump_bound (abs_nonneg _) ht)) hm

open ND Dimension

theorem large_integral {C G Z : ℝ → ℝ} {f : Space n → ℝ}
    (hf : Law 0 f) (hn : 2 ≤ n) (hw : w = 1/Real.sqrt n)
    (hb : b = BL.variance f / n)
    (hu : 25/36 ≤ b) (hv : b ≤ 1) (hs : w < b) (hm : 0 ≤ m)
    (s : Splits n (1-b) m C G Z)
    (upper : ∀ t, Forward b w m (t*Real.sqrt b) (QC.cdf f t-QC.Phi t))
    (lower : ∀ t, Reverse b w m (-t*Real.sqrt b) (QC.Phi t-QC.cdf f t)) :
    QC.kol f ≤ 0.53 * (1/Real.sqrt n + (1-BL.variance f/n)) := by
  have h₂ : w^2 ≤ 1/2 := by
    rw [hw,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  exact large hf hn hw hb hu hv hs s (fun t => (upper t).identity h₂)
    (fun t => (lower t).identity hm)

end Planar.Z8E