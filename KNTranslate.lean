import KNBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

theorem iterate (hK : PR.Solid K) (x : JW.E) (n : ℕ) :
    delta K (shell K (n • x) 1) ≤ (n:ℝ)*delta K (shell K x 1) := by
  induction n with
  | zero => simp [shell,delta]
  | succ n ih =>
    have hh := delta_shell K (shell K x 1) (n • x) one_pos
    rw [JS.shell_double,one_pow,one_mul] at hh
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (delta_triangle hK.compact (shell_compact hK (n • x) 1)
      (shell_compact hK (n • x+x) 1)).trans (add_le_add ih hh.le)

theorem far (hK : K ⊆ Metric.closedBall (0:JW.E) R) (hx : 2*R<‖x‖) :
    volume.real K ≤ delta K (shell K x 1) := by
  have he : K \ shell K x 1 = K := by
    refine Set.Subset.antisymm diff_subset (fun z hz => ⟨hz,?_⟩)
    rintro ⟨p,hp,rfl⟩
    have hh := Metric.mem_closedBall.mp (hK hz)
    have hk := Metric.mem_closedBall.mp (hK hp)
    simp only [dist_zero_right,one_smul] at hh
    rw [dist_zero_right] at hk
    have h := norm_sub_le (x+p) p
    rw [add_sub_cancel_right] at h
    linarith only [h,hh,hk,hx]
  rw [delta,he]
  exact le_add_of_nonneg_right measureReal_nonneg

theorem translation (hK : PR.Solid K) (hR : 0<R) (hk : K ⊆ Metric.closedBall (0:JW.E) R)
    (hx : delta K (shell K x 1) ≤ volume.real K/2) :
    ‖x‖*volume.real K ≤ 4*R*delta K (shell K x 1) := by
  have hn := delta_nn K (shell K x 1)
  rcases (norm_nonneg x).eq_or_lt with ht|ht
  · rw [← ht,zero_mul];positivity
  let n := ⌊2*R/‖x‖⌋₊+1
  have hn₁ : 2*R<‖n • x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)]
    apply (div_lt_iff₀ ht).mp
    simpa only [n,Nat.cast_succ] using Nat.lt_floor_add_one (2*R/‖x‖)
  have hn₂ : (n:ℝ)*‖x‖ ≤ 2*R+‖x‖ := by
    dsimp [n]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_right ((le_div_iff₀ ht).mp (Nat.floor_le (by positivity))) _
  have hh := mul_le_mul_of_nonneg_left ((far hk hn₁).trans (iterate hK x n)) ht.le
  linarith only [hh,mul_le_mul_of_nonneg_right hn₂ hn,mul_le_mul_of_nonneg_left hx ht.le]

end Planar.KN
