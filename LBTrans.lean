import LBSlice
import KTTransfer

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {r t u v w y s c d B D γ β η m τ : ℝ} {F : Set E} {z : E} {f g : E → ℝ}

open scoped Pointwise
open HG
variable {x : E} {C A U R p : ℝ} {K L : Set E}

theorem volume_delta (hK : IsCompact K) (hL : IsCompact L) :
    |volume.real K-volume.real L| ≤ delta K L := by
  have h₁ := measureReal_inter_add_diff hL.measurableSet (μ:=volume) hK.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hK.measurableSet (μ:=volume) hL.measure_lt_top.ne
  rw [inter_comm] at h₂
  rw [delta,abs_le]
  constructor <;> linarith only [h₁,h₂,
    measureReal_nonneg (μ:=volume) (s:=K \ L),measureReal_nonneg (μ:=volume) (s:=L \ K)]

theorem correction (hK : PR.Solid K) (h₀ : 0∈K) (x : E) (hr : 0<r) :
    delta K (shell K x 1) ≤ 2*delta K (shell K x r) := by
  have hi : shell K x r ⊆ shell K x 1 ∨ shell K x 1 ⊆ shell K x r := by
    rcases le_total r 1 with h|h
    · exact Or.inl (shell_mono hK h₀ hr h)
    exact Or.inr (shell_mono hK h₀ one_pos h)
  have he := KT.nested (shell_compact hK x r) (shell_compact hK x 1) hi
  rw [shell_vol K x zero_le_one,one_pow,one_mul,abs_sub_comm] at he
  rw [two_mul]
  exact (delta_triangle hK.compact (shell_compact hK x r)
    (shell_compact hK x 1)).trans (add_le_add_left
      (he.trans (volume_delta hK.compact (shell_compact hK x r))) _)


theorem iterate (hK : PR.Solid K) (x : E) (n : ℕ) :
    delta K (shell K (n • x) 1) ≤ (n:ℝ)*delta K (shell K x 1) := by
  induction n with
  | zero => simp [shell,delta]
  | succ n ih =>
    have hh := delta_shell K (shell K x 1) (n • x) one_pos
    rw [JS.shell_double,one_pow,one_mul] at hh
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (delta_triangle hK.compact (shell_compact hK (n • x) 1)
      (shell_compact hK (n • x+x) 1)).trans (add_le_add ih hh.le)

theorem far (hK : K ⊆ Metric.closedBall (0:E) R) (hx : 2*R<‖x‖) :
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

theorem translation (hK : PR.Solid K) (hR : 0<R) (hk : K ⊆ Metric.closedBall (0:E) R)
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


theorem body_vol (hu : 0<u) (ht : 0<t) :
    volume.real (slice u 0 t) = V₀ u*t^2 := by
  rw [slice_volume hu le_rfl ht.le,zero_mul,add_zero]

theorem body_shell (u : ℝ) (ht : 0<t) : slice u 0 t = shell (slice u 0 1) 0 t := by
  ext q
  rw [shell_iff ht,sub_zero]
  simp only [slice,mem_setOf_eq,mem_Icc,mul_zero,add_zero,
    PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ ht,div_le_iff₀ ht,
    add_mul,zero_mul,one_mul,mul_assoc,mul_div_cancel_right₀ _ ht.ne',
    div_mul_cancel₀ _ ht.ne']

end Planar.LB
