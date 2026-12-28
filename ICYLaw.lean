import ICYDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- The unaveraged fee of the exact angular test. -/
def actual (K : Set (Space n)) (p : Space n) (s c : ℝ) (R : Dir n → ℝ) (ω : Dir n) :=
  YH.fee n s (R ω) (trial K p s c R ω - YH.q n s * R ω)

/-- Exact realization of the angular cost, before continuous approximation.
No smoothness of the limiting body or normal representative is needed. -/
theorem actual_law (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K)
    (hz : 0∈interior K) (hp : p∈K) (hi : Integrable R (σ n)) (hf : ICX.Factored K R) (c : ℝ) :
    Integrable (actual K p s c R) (IBF.weight K) ∧
    (∫ ω, actual K p s c R ω ∂IBF.weight K) =
      IDE.loss n s (IBF.weight K) R (IDE.alpha n s c (supportMask K p) R)
        (IDE.gamma n s c (supportMask K p) R) := by
  obtain ⟨f,_,hf',he⟩ := extract_dual hk hz hi hf
  obtain ⟨ha,hg,ho⟩ := dual_data p s c hf'
  obtain ⟨hi',_,hu⟩ := IBH.whole_law hn hs hk hz hp hf' ha hg ho
  have ht := dual_field hk hz he p s c
  have hv : IBH.angular K p s f (IDE.alpha n s c (level p) f)
      (IDE.gamma n s c (level p) f) =ᵐ[IBF.weight K] actual K p s c R := by
    filter_upwards [he,ht] with ω hω h
    simp only [IBH.angular,IBH.test,IDB.slope,actual,trial,slope,h.1,h.2,hω]
    congr 1
    ring
  refine ⟨hi'.congr hv,(integral_congr_ae hv.symm).trans (hu.trans ?_)⟩
  apply integral_congr_ae
  filter_upwards [he,ht] with ω hω h
  simp only [IBH.normalCost,hω,h.1,h.2]

end Planar.ICY
