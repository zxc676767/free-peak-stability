import BBIPrice
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBI
open BAV BBX YH ICZ
variable {ε η c d x y z : ℝ}

open Dimension

theorem minima (hε : ε∈Ioo (0:ℝ) 1) (he : ε<η) :
    Opt 3 (bill 0 ε η) ε (marked 3 0 ε η) ∧
    Opt 3 (plain 0 ε η) ε (unmarked 3 0 ε η) ∧
    sInf (levels 3 (plain 0 ε η)) < sInf (levels 3 (bill 0 ε η)) := by
  have hn : 1<3 := by decide
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs le_rfl zero_le_one zero_le_one
  obtain ⟨d,hd,hb'⟩ := IDE.balance_exists hn hs le_rfl (by norm_num : (0:ℝ)≤2) le_rfl
  obtain ⟨h₁,h₂,h₃⟩ := marked_range hc hb
  obtain ⟨h₄,h₅⟩ := plain_range hd hb'
  have H := fits hε he hc hb h₁ h₂ h₃
  have H' := fits_plain hε he hd hb' h₄ h₅
  refine ⟨H,H',?_⟩
  rw [H.1.csInf_eq,H'.1.csInf_eq]
  exact BBX.strict hn hs hε.1 he

theorem distance (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η) :
    ∀ f, Realizes 0 (cut 3 ε) (cut 3 η) (mark 3 ε) f →
      Tendsto (fun d => FP.dist 0 (f d)/d) (𝓝[>] 0)
        (𝓝 (marked 3 0 ε η/(2*volume.real (cut 3 ε)))) := by
  intro f hf
  have hs : 0<1+((3:ℕ):ℝ)*0 := by norm_num
  exact BBD.limit (BBW.infimum (n:=2) (by decide) hs hε hη hf
    (fun _ h => (minima hε he).1.1.2 h))
    (fun _ hd hD => BBU.upper hs (by decide) hε hη he hf hd hD)

theorem recover (hε : ε∈Ioo (0:ℝ) 1) (hη : η∈Ioo (0:ℝ) 1) (he : ε<η) :
    ∃ (f : ℝ → Space 3 → ℝ) (d : ℝ → ℝ),
      Realizes 0 (cut 3 ε) (cut 3 η) (mark 3 ε) f ∧
      Tendsto d (𝓝[>] 0) (𝓝[>] 0) ∧
      (∀ᶠ b in 𝓝[>] 0, V.errorV 0 (f (d b))=b) ∧
      Tendsto (fun b => FP.dist 0 (f (d b))/Real.sqrt b) (𝓝[>] 0)
        (𝓝 (boundaryCoeff 3 0 ε)) :=
  BBY.recover (m:=1) (by norm_num) hε hη he (distance hε hη he)

end Planar.BBI
