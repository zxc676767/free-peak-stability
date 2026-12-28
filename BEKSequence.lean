import BEKBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEK
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}


/-- Every subsequence admits a further subsequence with a saturated frame. -/
def Refines (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ K F p Q, Frame s u v (P ∘ φ ∘ ψ) K F p Q ∧
      Saturated s u v (P ∘ φ ∘ ψ) K F p Q

/-- Every admissible frame along any subsequence is saturated. -/
def AllFrames (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ K F p Q, Frame s u v (P ∘ φ) K F p Q →
    Saturated s u v (P ∘ φ) K F p Q

private theorem refine_limit {g : ℕ → ℝ} {a : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (g ∘ φ ∘ ψ) atTop (𝓝 a)) : Tendsto g atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨φ,hφ,hφ'⟩ := strictMono_subseq_of_tendsto_atTop hq
  obtain ⟨ψ,hψ,hg⟩ := h _ hφ'
  exact ⟨φ ∘ ψ,hg⟩

theorem all_of_best (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hm : ModelBound m s) (hr : Best s P (BDP.C m s)) : AllFrames s u v P := by
  intro φ hφ K F p Q hw
  exact (hw.best_iff hs h hm).mp (Tendsto.comp hr hφ.tendsto_atTop)

theorem AllFrames.refines (hz : AllFrames s u v P)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto P atTop (near (m+2) s)) : Refines s u v P := by
  intro φ hφ
  obtain ⟨ψ,hψ,K,F,p,Q,hw⟩ := extract hs h (hf.comp hφ.tendsto_atTop)
  exact ⟨ψ,hψ,K,F,p,Q,hw,hz _ (hφ.comp hψ) K F p Q hw⟩

theorem Refines.best (hz : Refines s u v P) (h : Roots (m+2) s u v) :
    Best s P (BDP.C m s) := by
  apply refine_limit
  intro φ hφ
  obtain ⟨ψ,hψ,K,F,p,Q,hw,he⟩ := hz φ hφ
  have hb := (BAR.loss_zero hw.cost).mp he.2.2.2
  rw [hw.cost_eq he h] at hb
  exact ⟨ψ,hψ,hb⟩

theorem best_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hm : ModelBound m s) (hf : Tendsto P atTop (near (m+2) s)) :
    Best s P (BDP.C m s) ↔ Refines s u v P :=
  ⟨fun hr => (all_of_best hs h hm hr).refines hs h hf,fun hz => hz.best h⟩

theorem best_all_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hm : ModelBound m s) (hf : Tendsto P atTop (near (m+2) s)) :
    Best s P (BDP.C m s) ↔ AllFrames s u v P :=
  ⟨all_of_best hs h hm,fun hz => (hz.refines hs h hf).best h⟩

/-- The height profile and offset saturation hold on the original sequence.
The energy is independent of all subsequence and frame choices. -/
theorem Refines.profile (hz : Refines s u v P) :
    Spent m s u v P (OT.constant s u v)⁻¹ := by
  constructor
  · apply refine_limit
    intro φ hφ
    obtain ⟨ψ,hψ,K,F,p,Q,hw,he⟩ := hz φ hφ
    have hl := he.2.2.1.1
    rw [hw.energy he] at hl
    exact ⟨ψ,hψ,hl⟩
  apply refine_limit
  intro φ hφ
  obtain ⟨ψ,hψ,K,F,p,Q,hw,he⟩ := hz φ hφ
  exact ⟨ψ,hψ,he.2.2.1.2⟩

theorem profile (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hm : ModelBound m s) (hf : Tendsto P atTop (near (m+2) s))
    (hr : Best s P (BDP.C m s)) : Spent m s u v P (OT.constant s u v)⁻¹ :=
  ((best_iff hs h hm hf).mp hr).profile

end Planar.BEK
