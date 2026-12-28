import BBYEquality
import BBXCoefficient
import BAVRecovery

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Dimension BAV
variable {m : ℕ} {s ε η : ℝ}

/-- Reparametrize a sharp small-step expansion by every small positive
variance deficit. No attainment of the free-peak infimum is required. -/
theorem recover (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η)
    (H : ∀ f, Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f →
      Tendsto (fun d => FP.dist s (f d)/d) (𝓝[>] 0)
        (𝓝 (BBX.marked (m+2) s ε η/(2*volume.real (cut (m+2) ε))))) :
    ∃ (f : ℝ → Space (m+2) → ℝ) (d : ℝ → ℝ),
      Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV s (f (d b))=b) ∧
      Tendsto (fun b => FP.dist s (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (BBX.boundaryCoeff (m+2) s ε)) := by
  obtain ⟨_,f,d,hf,_,hd,hb,hr⟩ := exact_budget hs hε hη he
  refine ⟨f,d,hf,hd,hb,?_⟩
  have h := ((H f hf).comp hd).mul hr
  rw [div_mul_div_comm,mul_one,(BBX.coeffs hs hε he).1] at h
  refine h.congr' ?_
  filter_upwards [hd.eventually eventually_mem_nhdsWithin] with b hp
  have hp' : 0<d b := hp
  simp only [Function.comp_apply,div_mul_div_comm]
  rw [mul_comm (d b),mul_div_mul_right _ _ hp'.ne']

/-- At every sufficiently small budget the achieved normalized distance
strictly exceeds the unmarked benchmark and stays below the global liminf. -/
theorem strict_recovery (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
    (∀ f, Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f →
      Tendsto (fun d => FP.dist s (f d)/d) (𝓝[>] 0)
        (𝓝 (BBX.marked (m+2) s ε η/(2*volume.real (cut (m+2) ε))))) →
    ∃ (f : ℝ → Space (m+2) → ℝ) (d : ℝ → ℝ),
      Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun b => FP.dist s (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (BBX.boundaryCoeff (m+2) s ε)) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV s (f (d b))=b ∧
        FP.dist s (f (d b))/Real.sqrt b ∈
          Ioo (BBX.interiorCoeff (m+2) s ε) (IGH.lower m s)) := by
  filter_upwards [BBX.below_global hs,eventually_mem_nhdsWithin] with ε hu h₀
  intro η hη he H
  have hε : ε∈Ioo (0:ℝ) 1 := ⟨h₀,he.trans hη.2⟩
  obtain ⟨f,d,hf,hd,hb,ht⟩ := recover hs hε hη he H
  have hl := (BBX.coeffs hs hε he).2.2.2
  exact ⟨f,d,hf,hd,ht,hb.and (ht.eventually (isOpen_Ioo.mem_nhds ⟨hl,hu⟩))⟩

end Planar.BBY
