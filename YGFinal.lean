import YGStrict
import YGBinary
import YMResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- Exact free-peak coefficient on a specified recovery sequence. -/
theorem normalized_exact (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery K 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=Ref.T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop
      (𝓝 ((YJ.joint s K F/(2*volume.real K))/Real.sqrt E)) :=
  normalized hd hl hE he (YM.exact_distance hk hz hf hr hd hd' hl hl' hs hG hE he)

theorem matches_of_aligned (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) : Matches s K F (relaxed K F) := by
  intro d l R G hr hd hd' hl hl' hg he
  exact YM.exact_distance h.body h.center h.square hr hd hd' hl hl' hs hg
    ((PC.energy_iff h).mpr hi) he

/-- The joint bound holds for the unrestricted modulus at every small
budget. No matching sequence is assumed in this statement. -/
theorem global_lower (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) :
    let C := (YJ.joint s K F/(2*volume.real K))/Real.sqrt (relaxed K F)
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) :=
  modulus_lower h hs hi (matches_of_aligned h hs hi)

/-- If the angular optimum requires a nonzero intercept, the global
lower bound obtained from this trace strictly improves its median bound.
The no-fit hypothesis already rules out all zero-energy traces. -/
theorem strict_global (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hno : ¬∃ x, QC.best K F=QC.cost K F 0 x) :
    let E := relaxed K F
    let base := (QC.best K F/volume.real K*XV.rate (m+2) s)/Real.sqrt E
    let improved := (YJ.joint s K F/(2*volume.real K))/Real.sqrt E
    0<base ∧ base < improved ∧
      improved≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  have hi := nonaffine_of_no_fit h hno
  exact strict_of_lower h hs hi (Matches.lower (matches_of_aligned h hs hi)) hno

theorem binary_exact {c t β : ℝ} (hk : PR.Solid K) (hz : 0∈interior K)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery K 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=Ref.T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hm : (∫ ω, OP.power K ω*F ω ∂σ (m+2))=0)
    (ht : 1<t) (ht' : ∀ᵐ ω ∂σ (m+2), F ω=t ∨ F ω= -1)
    (hK : ∀ y∈K, -y∈K) (hF : ∀ᵐ ω ∂σ (m+2), F (-ω)=F ω)
    (hc : c∈Ioo (-1:ℝ) 1) (ho : YB.Opt (m+2) s t c β) :
    let rate := fun u => ((m+2:ℕ):ℝ)*YH.price (m+2) s u/(2*Real.sqrt E)
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop (𝓝 (rate c)) ∧
      rate 0 < rate c ∧ rate c < (2*t/(t+1))*rate 0 := by
  obtain ⟨hv,hh⟩ := binary_rate hk hz hf hr hd hd' hs hE hm ht ht' hK hF hc ho
  have ht₀ := normalized_exact hk hz hf hr hd hd' hl hl' hs hG hE he
  rw [hv] at ht₀
  exact ⟨ht₀,hh⟩

end Planar.YG
