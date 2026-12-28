import LSBasis
noncomputable section
open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LS
open Dimension
variable {n : ℕ} {A B C : Set (Space n)} {x y z : Space n} {r : ℝ}

def box (n : ℕ) : Set (Space n) := {x | ∀ i, (frame n).coord i x ∈ Ioo (0:ℝ) (1/(n:ℝ))}

theorem box_ball (hn : 0<n) : ∃ z : Space n, ∃ r>0, ball z r ⊆ box n := by
  have h0 : IsOpen (box n) := by
    simp only [box,setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage ((frame n).coord i).continuous_of_finiteDimensional
  let b := frame n
  obtain ⟨z,hz⟩ := b.equivFun.surjective (fun _ => (1/(n:ℝ))/2)
  have he : z ∈ box n := by
    intro i
    change b.equivFun z i ∈ _
    rw [hz]
    have h : 0 < 1/(n:ℝ) := by positivity
    exact ⟨by linarith,by linarith⟩
  exact ⟨z,Metric.isOpen_iff.mp h0 _ he⟩

theorem box_in (hn : 0<n) (hc : Convex ℝ C)
    (h0 : (0:Space n) ∈ C) (hb : ∀ i, frame n i ∈ C) :
    box n ⊆ C := by
  intro x hx
  let b := frame n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht (i) : ((n:ℝ)*b.coord i x) • b i ∈ C := by
    have hh : 0 < (n:ℝ)*b.coord i x := mul_pos hp (hx i).1
    have hl : (n:ℝ)*b.coord i x ≤ 1 := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hp).mp (hx i).2).le
    simpa only [smul_zero,add_zero] using hc (hb i) h0 hh.le (sub_nonneg.mpr hl)
      (by ring : (n:ℝ)*b.coord i x+(1-(n:ℝ)*b.coord i x)=1)

  have he := hc.sum_mem (t:=Finset.univ) (w:=fun _ => (n:ℝ)⁻¹)
    (z:=fun i => ((n:ℝ)*b.coord i x) • b i)
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => ht i)
  simp only [smul_smul,inv_mul_cancel_left₀ hp.ne'] at he
  change (∑ i, b.repr x i • b i) ∈ C at he
  rwa [b.sum_repr] at he

theorem coord_norm (h : ∀ i, |(frame n).coord i x| ≤ 1) : ‖x‖ ≤ (n:ℝ) := by
  let b := frame n
  have hn (i : Fin n) : ‖b.repr x i • b i‖ ≤ 1 := by
    have he : ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
    rw [norm_smul,he,mul_one]
    exact h i
  calc
    _ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i : Fin n, (1:ℝ) := norm_sum_le_of_le _ fun i _ => hn i
    _ = _ := by simp

end Planar.LS
