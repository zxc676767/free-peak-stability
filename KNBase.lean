import KTTransfer
import JWLimit

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KN
open Dimension ND Ref BP BL HG
variable {x y z w : JW.E} {s t p u v c d r A B C D R τ : ℝ}
  {f g : JW.E → ℝ} {K L : Set JW.E}

abbrev lawFn := JW.lawFn 0
def shift (c : ℝ) (g : JW.E → ℝ) := Real.log (M g) - Real.log (M (lawFn c))
abbrev body := JW.slice 0 1
abbrev V₀ := Warp.V

theorem Vpos : 0<V₀ := JW.constants.1

theorem body_vol (ht : 0<t) : volume.real (JW.slice 0 t) = V₀*t^3 := by
  rw [JW.slice,JW.poly_volume le_rfl ht.le]
  norm_num [FG.poly,V₀]

theorem body_compact (c t : ℝ) : IsCompact (JW.slice c t) := JW.compact ..

theorem body_solid (ht : 0<t) : PR.Solid (JW.slice 0 t) := by
  refine ⟨body_compact _ _,?_,by rw [body_vol ht];exact mul_pos Vpos (pow_pos ht _)⟩
  intro q hq q' hq' α β ha hb he
  simpa only [← add_mul,he,one_mul] using JW.mix ha hb he hq hq'

theorem body_shell (ht : 0<t) : JW.slice 0 t = shell body 0 t := by
  ext q
  rw [shell_iff ht,sub_zero]
  simp only [body,JW.slice,JW.cut,mem_setOf_eq,mem_Icc,mul_zero,add_zero,
    PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ ht,div_le_iff₀ ht,
    add_mul,zero_mul,one_mul,mul_assoc,mul_div_cancel_right₀ _ ht.ne',
    div_mul_cancel₀ _ ht.ne']

theorem volume_delta (hK : IsCompact K) (hL : IsCompact L) :
    |volume.real K-volume.real L| ≤ delta K L := by
  have h₁ := measureReal_inter_add_diff hL.measurableSet (μ:=volume) hK.measure_lt_top.ne
  have h₂ := measureReal_inter_add_diff hK.measurableSet (μ:=volume) hL.measure_lt_top.ne
  rw [inter_comm] at h₂
  rw [delta,abs_le]
  constructor <;> linarith only [h₁,h₂,
    measureReal_nonneg (μ:=volume) (s:=K \ L),measureReal_nonneg (μ:=volume) (s:=L \ K)]

theorem correction (hK : PR.Solid K) (h₀ : 0∈K) (x : JW.E) (hr : 0<r) :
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

end Planar.KN
