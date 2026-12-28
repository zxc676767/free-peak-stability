import IDEMask
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IDE
open Ref YH ICZ
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R B V : Ω → ℝ} {C : Set Ω}

theorem star_cap (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ M>0, ∀ c∈Ioo (-1:ℝ) 1, priceStar n s c ≤ M := by
  obtain ⟨z,hz,he⟩ := a_mean (by omega) (reduced_pos hn hs)
  have hm : z ∈ Ioo (-1:ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
  have ht : aStar n s z=q n s := by rw [aStar,he,mean_eq hn hs]
  refine ⟨priceStar n s z,(price_pos (by omega) hs hm).trans (premium hn hs hm),fun c hc => ?_⟩
  simpa only [ht,sub_self,mul_zero,add_zero] using star_support hn hs hm hc

theorem modulus (hn : 1<n) (hs : 0<1+(n:ℝ)*s) {M ε : ℝ} (he : 0≤ε)
    (hM : ∀ c∈Ioo (-1:ℝ) 1, priceStar n s c ≤ M)
    (hR : Integrable R μ) {D : Set Ω} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hle : contactMass μ C R ≤ contactMass μ D R + ε) :
    value n s μ C R ≤ value n s μ D R + ε*M := by
  have hh := (split hR hC).trans (split hR hD).symm
  obtain ⟨c,hc,hb⟩ := balance_exists hn hs (YJ.plus_nn μ R)
    (YJ.minus_nn (μ.restrict Cᶜ) R) (YJ.minus_nn (μ.restrict C) R)
  unfold value
  rw [score_eq hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) (YJ.minus_nn _ _) hc hb]
  apply le_trans _ (add_le_add (le_score hn hs (YJ.plus_nn μ R)
    (YJ.minus_nn (μ.restrict Dᶜ) R) (YJ.minus_nn (μ.restrict D) R) hc) le_rfl)
  unfold payoff
  have hk := YJ.flip hc
  have hp := price_pos (by omega) hs hk
  have h₁ := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (premium hn hs hk).le)
  have h₂ := mul_le_mul_of_nonneg_left (show priceStar n s (-c)-price n s (-c) ≤ M by
    linarith only [hM _ hk,hp]) he
  unfold contactMass at h₁
  linarith only [h₁,h₂,congrArg (fun y => y*price n s (-c)) hh]

end Planar.IDE