import QIFactor
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

/-- The proportionality factor for the image of Lebesgue measure can be
infinite. Absolute continuity only needs the null-set implication. -/
theorem linear_image_ac {ν : Measure (Vec n)} (h : ν ≪ volume)
    (F : Vec n →ₗ[ℝ] Vec m) (hF : Function.Surjective F) : ν.map F ≪ volume := by
  obtain ⟨c,_,hc⟩ := F.exists_map_addHaar_eq_smul_addHaar volume volume hF
  refine (h.map F.continuous_of_finiteDimensional.measurable).trans ?_
  rw [hc]
  exact (Measure.AbsolutelyContinuous.refl volume).smul_left c

theorem surjections {μ : Measure SeqR} (h : ∀ n, 0 < n → μ.map (pre n) ≪ volume)
    (m : ℕ) (L : SeqR →L[ℝ] Vec m) (hL : Function.Surjective L) : μ.map L ≪ volume := by
  obtain ⟨n,hn,F,hf⟩ := prefix_factor L
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := hL y
    exact ⟨pre n x,(congrFun hf x).symm.trans hx⟩
  rw [hf,← Measure.map_map F.continuous_of_finiteDimensional.measurable (pre_meas n)]
  exact linear_image_ac (h n hn) F hF

end Planar.QP
