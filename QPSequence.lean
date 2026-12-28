import QIProcess
import QPSegment
import QBThird

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


def idx (r i : ℕ) : ℕ :=
  if hr : 0 < r then (B_index hr (Nat.succ_pos i)).exists.choose else 0

def output (r : ℕ) (β : ℝ) (x : SeqR) : SeqR := fun i =>
  coord r β (N (idx r i)) (i - B r (idx r i)) (x (B r (idx r i))) (x i)

theorem output_meas (r : ℕ) (β : ℝ) : Measurable (output r β) := by
  apply measurable_pi_lambda
  intro i
  unfold output coord
  unfold QL.scale QL.latent
  split_ifs <;> fun_prop

theorem output_at (hr : 0 < r) {i : ℕ} (hi : i < r*N j) (x : SeqR) :
    output r β x (B r j + i) =
      coord r β (N j) i (x (B r j)) (x (B r j+i)) := by
  have he : idx r (B r j+i) = j := by
    rw [idx,dif_pos hr]
    have H := B_index hr (Nat.succ_pos (B r j+i))
    exact H.unique H.exists.choose_spec ⟨by omega,by rw [B_succ];omega⟩
  rw [output,he,Nat.add_sub_cancel_left]

def process (r : ℕ) (β : ℝ) : Measure SeqR := iidSeq.map (output r β)

instance process_prob (r : ℕ) (β : ℝ) : IsProbabilityMeasure (process r β) :=
  isProbabilityMeasure_map (output_meas _ _).aemeasurable

structure Prefix (r : ℕ) (β : ℝ) (n : ℕ) (F : Vec n → Vec n) (U : Vec n → ℝ)
    (v a : ℝ) : Prop where
  consistent : ∀ z, pre n (output r β z) = F (pre n z)
  spec : Spec (raw n) F U v a

theorem start (r : ℕ) (β : ℝ) :
    Prefix r β (B r 0) (QL.unif (B r 0)) (fun _ => 0) (β * B r 0) (thirdSum r β 0) := by
  rw [B_zero]
  simp only [Nat.cast_zero,mul_zero,thirdSum,Finset.range_zero,Finset.sum_empty]
  exact ⟨fun _ => Subsingleton.elim _ _,uniform 0⟩

end Planar.QP
