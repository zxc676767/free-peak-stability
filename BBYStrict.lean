import BBYDepths
import BBYBudget

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.BBY
open Dimension BAV
variable {m : ℕ} {s ε η C : ℝ}

theorem modulus_gap (hs : 0<1+((m+2:ℕ):ℝ)*s) (hC : C<IGH.lower m s)
    {G : ℝ → Space (m+2) → ℝ}
    (hG : Tendsto (fun b => FP.dist s (G b)/Real.sqrt b) (𝓝[>] 0) (𝓝 C)) :
    ∃ γ>0, ∀ᶠ b in 𝓝[>] (0:ℝ),
      FP.dist s (G b)+γ*Real.sqrt b < FP.modulus (m+2) s b := by
  obtain ⟨D,hD,hD'⟩ := exists_between hC
  obtain ⟨E,hE,hE'⟩ := exists_between hD'
  obtain ⟨B,_,hb⟩ := HI.sharp_lower (by omega) hs
  have hl : ∀ᶠ b in 𝓝[>] (0:ℝ), B ≤ FP.modulus (m+2) s b / Real.sqrt b :=
    (hb.and eventually_mem_nhdsWithin).mono fun b h =>
      (le_div_iff₀ (Real.sqrt_pos.mpr h.2)).mpr h.1
  have hi := eventually_lt_of_lt_liminf hE' (isBoundedUnder_of_eventually_ge hl)
  refine ⟨E-D,sub_pos.mpr hE,?_⟩
  filter_upwards [hG.eventually_lt_const hD,hi,eventually_mem_nhdsWithin] with b h₁ h₂ hp
  have hr := Real.sqrt_pos.mpr (show 0<b from hp)
  linarith only [(div_lt_iff₀ hr).mp h₁,(lt_div_iff₀ hr).mp h₂]

/-- A strict contact premium for a fixed pair of bodies is compatible
with a strict order-sqrt(b) shortfall from the unrestricted optimum. -/
theorem separation (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η∈Ioo (0:ℝ) 1, ε<η →
    (∀ f, Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f →
      Tendsto (fun d => FP.dist s (f d)/d) (𝓝[>] 0)
        (𝓝 (BBX.marked (m+2) s ε η/(2*volume.real (cut (m+2) ε))))) →
    ∃ (f : ℝ → Space (m+2) → ℝ) (d : ℝ → ℝ) (γ : ℝ), 0<γ ∧
      Realizes s (cut (m+2) ε) (cut (m+2) η) (mark (m+2) ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      Tendsto (fun b => FP.dist s (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (BBX.boundaryCoeff (m+2) s ε)) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV s (f (d b))=b ∧
        BBX.interiorCoeff (m+2) s ε * Real.sqrt b < FP.dist s (f (d b)) ∧
        FP.dist s (f (d b))+γ*Real.sqrt b < FP.modulus (m+2) s b) := by
  filter_upwards [strict_recovery hs,BBX.below_global hs] with ε h h'
  intro η hη he H
  obtain ⟨f,d,hf,hd,ht,hb⟩ := h η hη he H
  obtain ⟨γ,hγ,hg⟩ := modulus_gap hs h' (G:=fun b => f (d b)) ht
  refine ⟨f,d,γ,hγ,hf,hd,ht,?_⟩
  filter_upwards [hb,hg,eventually_mem_nhdsWithin] with b h₁ h₂ h₃
  exact ⟨h₁.1,(lt_div_iff₀ (Real.sqrt_pos.mpr h₃)).mp h₁.2.1,h₂⟩

end Planar.BBY
