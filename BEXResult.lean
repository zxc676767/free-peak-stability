import BEXReal
import BDYResult
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEX
open Dimension ND NI NP NJ OP
variable {n : ℕ} {K Y : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}
  {s c : ℝ} {p : Space (n+2)}

/-- At a fixed price parameter the artificial mask has a dual optimizer.
Its normalization row is one, regardless of the contact mask. -/
theorem dual (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (A B : Set (Space (n+2))) (p : Space (n+2)) (ε : ℝ) :
    ∃ a, BDY.Certificate s l (fun _ => 1) (fun i => if 1-ε≤l i p then 0 else 1) m c a ∧
      (∑ i, m i*a i*(supVal B (l i)-supVal A (l i))) =
        BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) := by
  rw [BEW.artificial_value hk hi hf]
  exact BDY.dual (by omega) hs hc (BCW.weights hf) _ _

theorem mark (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (A B : Set (Space (n+2))) (p : Space (n+2)) (ε : ℝ) :
    ∃ a : ι → ℝ,
      (∀ i, a i ∈ Icc (-(if 1-ε≤l i p then ICZ.priceStar (n+2) s c else YH.price (n+2) s c))
        (YH.price (n+2) s (-c))) ∧
      (∀ x, ∑ i, m i*a i*l i x=0) ∧ (∑ i, m i*a i)=0 ∧
      (∑ i, m i*a i*(supVal B (l i)-supVal A (l i))) =
        BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) := by
  obtain ⟨a,ha,he⟩ := dual hk hi hf hs hc A B p ε
  refine ⟨a,fun i => ?_,ha.2.1,?_,he⟩
  · by_cases h : 1-ε≤l i p <;> simpa [h,BCL.negPrice] using ha.1 i
  simpa only [mul_one] using ha.2.2

/-- All certificates for a fixed parameter have the same admissible
positive perturbation scale, independently of the number of rows. -/
theorem perturb (hk : PR.Solid K) (hf : BCW.Facets K l (fun _ => 1) m)
    {k a : ι → ℝ} (ha : BDY.Certificate s l (fun _ => 1) k m c a)
    {τ : ℝ} (ht : 0≤τ) (ht' : τ*YH.price (n+2) s (-c) < 1) :
    ∃ B w, PR.Solid B ∧ 0∈interior B ∧
      BCW.Facets B l w (fun i => (1-τ*a i)*m i) := by
  refine BEG.marked (by omega) hk hf (fun i => sub_pos.mpr ?_) ha.2.1
  exact (mul_le_mul_of_nonneg_left (ha.1 i).2 ht).trans_lt ht'

end Planar.BEX
