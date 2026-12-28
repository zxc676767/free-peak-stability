import QPBase
import Mathlib.Probability.ProductMeasure

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
variable {m n : ℕ}

abbrev SeqR := ℕ → ℝ
def iidSeq : Measure SeqR := Measure.infinitePi (fun _ => CX.noise)
instance iidSeq_prob : IsProbabilityMeasure iidSeq := by unfold iidSeq;infer_instance
def pre (n : ℕ) (x : SeqR) : Vec n := fun i => x i

theorem pre_meas (n : ℕ) : Measurable (pre n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

theorem pre_mp (n : ℕ) : MeasurePreserving (pre n) iidSeq (raw n) := by
  refine ⟨pre_meas n,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let t := fun i : ℕ => if h : i < n then s ⟨i,h⟩ else univ
  have ht (i : ℕ) (hi : i ∈ Finset.range n) : MeasurableSet (t i) := by
    simpa only [t,dif_pos (Finset.mem_range.mp hi)] using hs ⟨i,Finset.mem_range.mp hi⟩
  have he : pre n ⁻¹' univ.pi s = (↑(Finset.range n) : Set ℕ).pi t := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro hx i hi
      simpa only [t,dif_pos hi] using hx ⟨i,hi⟩
    intro hx i
    simpa only [t,dif_pos i.isLt] using hx i i.isLt
  rw [Measure.map_apply (pre_meas n) (MeasurableSet.univ_pi hs),he,iidSeq,
    Measure.infinitePi_pi _ ht,Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp [t,i.isLt]

end Planar.QP
