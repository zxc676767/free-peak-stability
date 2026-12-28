import BEWResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEW
open Dimension ND NP NJ OP
variable {n : ℕ} {K : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}

/-- A change of variables transfers the real contact mask to offsets
relative to the marked point, without sign or compactness conditions. -/
theorem center {d : ℕ} {ι : Type*} [Fintype ι] {L : ι → Dual (d+1)}
    {h k : ι → ℝ} {p : Space (d+1)} (he : ∀ i, k i = h i-L i p) (g w : ι → ℝ)
    (s c : ℝ) : BDY.value s L h k g w c = ⨅ β, ⨅ x, BCL.bill s L k g w c β x := by
  unfold BDY.value
  refine iInf_congr fun β => ?_
  refine (Equiv.addRight (β • p)).iInf_congr fun x => ?_
  have hx : BCL.shift L k β (x+β • p) = BCL.shift L h β x := by
    funext i
    simp only [BCL.shift,map_add,map_smul,smul_eq_mul,he]
    ring
  rw [BCL.bill_cost,Equiv.coe_addRight,hx]
  rfl

theorem real_bill (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (A B : Set (Space (n+2))) (s c : ℝ)
    (p : Space (n+2)) :
    BEO.value s c K (BEO.speed K A B) (ICW.contact K p) =
    ⨅ β, ⨅ x, BCL.bill s l (fun i => 1-l i p)
      (fun i => supVal B (l i)-supVal A (l i)) m c β x := by
  rw [real_value hk hi hf]
  exact center (p:=p) (fun _ => rfl) _ _ _ _

end Planar.BEW
