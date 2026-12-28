import BEVResult
import BEOBase
import BDYBase
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEW
open Dimension ND NP NJ OP
variable {n : ℕ} {K : Set (Space (n+2))}
  {ι : Type} [Fintype ι] {l : ι → Dual (n+2)} {m : ι → ℝ}

private theorem match_fee {n : ℕ} (s c : ℝ) {P : Prop} {z : ℝ}
    (he : P ↔ z=0) (u : ℝ) {r : ℝ} (hr : 0≤r) :
    BEO.fee n s c P (r*u) =
      r*BCL.charge (YH.price n s (-c)) (BCL.negPrice n s c z) u := by
  have hm (a : ℝ) : max (r*a) 0 = r*max a 0 := by
    rcases le_total a 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr h),mul_zero]
    rw [max_eq_left h,max_eq_left (mul_nonneg hr h)]
  simp only [BEO.fee,he,BCL.negPrice,BCL.charge,BBX.contact,BBX.ordinary,←mul_neg,hm]
  split <;> ring

theorem fit (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) {C : Set (Dir (n+2))} {k : ι → ℝ}
    (hC : ∀ ω i, nu K 0 ω = l i → (ω∈C ↔ k i=0))
    (A B : Set (Space (n+2))) (s c β : ℝ) (x : Space (n+2)) :
    BEO.fit s c K (BEO.speed K A B) C β x =
    BCT.game (n+1) s k m c
      ((fun i => supVal B (l i)-supVal A (l i)) - BCL.shift l (fun _ => 1) β x) := by
  unfold BEO.fit BCT.game BCL.cost
  refine BEV.integral hk hi hf _ _ ?_
  intro ω i hω
  have hp : 0 ≤ power K ω := pow_nonneg (ray hk hi (dir_nz ω)).1.le _
  simp only [YJ.residual,BEO.speed,BEO.field,hω,Pi.sub_apply,BCL.shift,mul_one,
    add_comm β (l i x)]
  exact match_fee s c (hC ω i hω) _ hp

theorem artificial (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (A B : Set (Space (n+2))) (s c : ℝ)
    (p : Space (n+2)) (ε : ℝ) (β : ℝ) (x : Space (n+2)) :
    BEO.fit s c K (BEO.speed K A B) (BDN.artificial K p ε) β x =
    BCT.game (n+1) s (fun i => if 1-ε≤l i p then 0 else 1) m c
      ((fun i => supVal B (l i)-supVal A (l i)) - BCL.shift l (fun _ => 1) β x) := by
  refine fit hk hi hf ?_ A B s c β x
  intro ω i hω
  simp [BDN.artificial,hω]

theorem artificial_value (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (A B : Set (Space (n+2))) (s c : ℝ)
    (p : Space (n+2)) (ε : ℝ) :
    BEO.value s c K (BEO.speed K A B) (BDN.artificial K p ε) =
    BDY.value s l (fun _ => 1) (fun i => if 1-ε≤l i p then 0 else 1)
      (fun i => supVal B (l i)-supVal A (l i)) m c := by
  simp only [BEO.value,BDY.value,artificial hk hi hf]

theorem real (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (A B : Set (Space (n+2))) (s c : ℝ)
    (p : Space (n+2)) (β : ℝ) (x : Space (n+2)) :
    BEO.fit s c K (BEO.speed K A B) (ICW.contact K p) β x =
    BCT.game (n+1) s (fun i => 1-l i p) m c
      ((fun i => supVal B (l i)-supVal A (l i)) - BCL.shift l (fun _ => 1) β x) := by
  refine fit hk hi hf ?_ A B s c β x
  intro ω i hω
  simp only [ICW.contact,mem_setOf_eq,hω,sub_eq_zero]
  exact eq_comm

theorem real_value (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : BCW.Facets K l (fun _ => 1) m) (A B : Set (Space (n+2))) (s c : ℝ)
    (p : Space (n+2)) :
    BEO.value s c K (BEO.speed K A B) (ICW.contact K p) =
    BDY.value s l (fun _ => 1) (fun i => 1-l i p)
      (fun i => supVal B (l i)-supVal A (l i)) m c := by
  simp only [BEO.value,BDY.value,real hk hi hf]

end Planar.BEW
