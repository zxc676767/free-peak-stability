import KDMesh
import KDTel

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.KD


variable {x y z a b t u v r p q : ℝ} {W F G H D : ℝ → ℝ}
theorem Control.line (h : Control H D W t) (m : ℕ)
    {d : ℝ × ℝ} (hd : d.1 ∈ I ∧ d.2 ∈ I) :
    ((1-t)*t)*|H d.1-H d.2| ≤ 2*(step W m 0 d-step W m (m+1) d) +
      D (P m 1 d)+D (P m 0 d)+
      ∑ i ∈ Finset.range (m+1), (D (P m (i+1) d)+D (P m (i+2) d)) := by
  let f := fun i => ((1-t)*t)*H (P m i d)
  let g := fun i => D (P m i d)
  let w := fun i => step W m i d
  have h1 (i : ℕ) (hi : i ≤ m) :
      |f (i+1)-f (i+2)| ≤ w i-w (i+1)+g (i+1)+g (i+2) := by
    unfold f
    rw [← mul_sub]
    exact h.edge (mesh_mem hd (by omega)) (mesh_mem hd (by omega))
      (mesh_mem hd (by omega)) (mesh_eq m i d)
  have h0 : |f 1-f 0| ≤ w 0-w 1+g 1+g 0 := by
    unfold f
    rw [← mul_sub]
    have he := h.edge (mesh_mem (m:=m) (i:=2) hd (by omega))
      (mesh_mem (m:=m) (i:=1) hd (by omega)) (mesh_mem (m:=m) (i:=0) hd (by omega))
      ((add_comm _ _).trans (mesh_eq m 0 d))
    unfold w g step
    norm_num at he ⊢
    linarith only [he]
  have hh := telescope m h1 h0 (fun i hi => step_anti h.curve hd hi)
  have ht := mul_nonneg (sub_nonneg.mpr h.weight.2) h.weight.1
  unfold f at hh
  rw [mesh_first,mesh_last,← mul_sub,abs_mul,abs_of_nonneg ht] at hh
  exact hh
end Planar.KD
