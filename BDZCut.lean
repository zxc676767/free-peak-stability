import BDPResult
import BDWBudget
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDZ
variable {w L R I E : ℝ} {d a r e J : ℕ → ℝ}

open Dimension ND NP NJ BCW BAV BBF
variable {m : ℕ} {s ε η : ℝ}


theorem cut_facets (he : ε∈Ioo (0:ℝ) 1) :
    ∃ b, Facets (NJ.center (cut (m+2) ε) 0) normal (bound ε) b := by
  have hn : 1<m+2 := by omega
  have hi (i : Side (m+2)) : normal i≠0 := by
    intro h
    have hu := focus_eq hn ε i
    rw [h,ContinuousLinearMap.zero_apply] at hu
    obtain ⟨b,i|⟨⟩⟩ := i
    · exact zero_ne_one hu
    exact (zero_lt_one.trans (width_gt hn he)).ne hu
  have hk := OP.center_body (cut_solid hn he) 0
  have hh (x : Space (m+2)) : x∈NJ.center (cut (m+2) ε) 0 ↔
      ∀ i, normal i x ≤ bound ε i := by simpa [NJ.center] using (mem_cut (ε:=ε) x)
  obtain ⟨o,E,z₀,ha,hz,hj,hl⟩ := BCN.charts hk hh (focus_eq hn ε) (focus_lt hn he) hi
  exact ⟨fun i => volume.real (BCF.tangential (E i)
    (BCF.face (NJ.center (cut (m+2) ε) 0) (normal i) (bound ε i)))/z₀ i,
    hh,focus ε,o,E,z₀,ha,focus_eq hn ε,focus_lt hn he,hz,hj,hl,fun _ => rfl⟩

theorem mismatch (ht : η∈Ioo (0:ℝ) 1) (hne : ε≠η)
    (b : ℝ) (x : Space (m+2)) (h : ∀ i, supVal (cut (m+2) η) (normal i) -
      normal i x - b * bound ε i=0) : False := by
  have hn : 1<m+2 := by omega
  have hx (i : Fin (m+2) ⊕ Unit) :
      supVal (cut (m+2) η) (posNormal i) + supVal (cut (m+2) η) (-posNormal i) =
      2*b*bound ε (true,i) := by
    have hu := h (true,i)
    have hv := h (false,i)
    simp only [normal,if_true,Bool.false_eq_true,if_false,ContinuousLinearMap.neg_apply] at hu hv
    rw [show bound ε (false,i) = bound ε (true,i) from rfl] at hv
    linarith only [hu,hv]
  have h₁ := hx (.inl 0)
  have h₂ := hx (.inr ())
  simp only [posNormal,bound,(axes hn ht 0).1,(axes hn ht 0).2] at h₁
  simp only [posNormal,bound,(diagonals hn ht).1,(diagonals hn ht).2] at h₂
  rw [show b=1 by linarith only [h₁]] at h₂
  unfold BAV.width at h₂
  exact hne (by linarith only [h₂])

end Planar.BDZ
