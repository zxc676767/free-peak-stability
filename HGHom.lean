import HGBase

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

theorem shell_diff (U V : Set (Space n)) (z : Space n) (hd : 0 < d) :
    shell (U \ V) z d = shell U z d \ shell V z d := by
  ext x
  rw [mem_diff,shell_iff hd,shell_iff hd,shell_iff hd]
  exact Iff.rfl

theorem delta_shell (U V : Set (Space n)) (z : Space n) (hd : 0<d) :
    delta (shell U z d) (shell V z d) = d^n * delta U V := by
  rw [delta,delta,← shell_diff U V z hd,← shell_diff V U z hd,
    shell_vol _ z hd.le,shell_vol _ z hd.le,mul_add]

theorem shell_twice (W : Set (Space n)) (z : Space n) (hu : 0<u) (v : ℝ) :
    shell (shell W z u) (z-(v/u) • z) (v/u) = shell W z v := by
  rw [shell,shell,shell,image_image]
  apply congrArg (fun f => f '' W)
  ext x
  rw [smul_add,smul_smul,div_mul_cancel₀ _ hu.ne',← add_assoc,sub_add_cancel]

theorem contraction (hU : IsCompact U) (hV : IsCompact V)
    (hW : PR.Solid W) (z : Space n) (hu : 0<u) (hv : u ≤ v) :
    delta U (shell V (z-(u/v) • z) (u/v)) ≤
    delta U (shell W z u) + delta V (shell W z v) := by
  have hp := hu.trans_le hv
  have hd := div_pos hu hp
  have hsub : IsCompact (shell V (z-(u/v) • z) (u/v)) :=
    hV.image (by fun_prop)
  apply (delta_triangle hU (shell_compact hW z u) hsub).trans
  apply add_le_add_left
  rw [delta_symm,← shell_twice W z hp u,delta_shell V _ _ hd]
  exact mul_le_of_le_one_left (delta_nn ..)
    (pow_le_one₀ hd.le ((div_le_one hp).mpr hv))

end Planar.HG
