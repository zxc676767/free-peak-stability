import NNInvariant
import LUWeighted
import NAGap

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NN
open Dimension NI ND
variable {n : ℕ} {ι : Type} {L : ι → Space n →L[ℝ] ℝ}
    {h w b d : ι → ℝ} {x y p : Space n} {s t r a u v : ℝ} {I : Set ι}

variable {D : ι → Space (n+1) →L[ℝ] ℝ} {i : ι} {E : Chart n}

open LW HG BL
variable {U V W : Set (Space n)} {z : Space n} {K : ℝ}
theorem unscale (hn : 0<n) (hu : PR.Solid U) (hv : PR.Solid V) (h₀ : 0∈U) (z : Space n) :
    delta (shell U z 1) V ≤ |volume.real V-volume.real U|+err U V z*volume.real V := by
  have hr := div_pos (rad_pos hv) (rad_pos hu)
  have h₁ := shell_compact hu z 1
  have h₂ := shell_compact hu z (rad V/rad U)
  refine (delta_triangle h₁ h₂ hv.compact).trans ?_
  rw [err,div_mul_cancel₀ _ hv.pos.ne']
  apply add_le_add_right
  have hvol : volume.real (shell U z (rad V/rad U))=volume.real V := by
    rw [shell_vol _ _ hr.le,div_pow,rad_pow _ hn,rad_pow _ hn,div_mul_cancel₀ _ hu.pos.ne']
  have hv₀ : volume.real (shell U z 1)=volume.real U := by rw [shell_vol _ _ zero_le_one,one_pow,one_mul]
  rcases le_total 1 (rad V/rad U) with hh|hh
  · rw [NA.nested_delta h₁ h₂ (shell_mono hu h₀ one_pos hh),hvol,hv₀]
    exact le_abs_self _
  rw [delta_symm,NA.nested_delta h₂ h₁ (shell_mono hu h₀ hr hh),hvol,hv₀,abs_sub_comm]
  exact le_abs_self _

def factor (U V : Set (Space n)) :=
  (n:ℝ)*(scale U V (1/2))^(n-1)*min ((1/2)*rad U) ((1-1/2)*rad V)

theorem control (hn : 0<n) (hu : PR.Solid U) (hv : PR.Solid V)
    (hw : IsCompact W) (hm : JS.mix U V (1/2)⊆W) (hk : 0<K)
    (hz : factor U V*(err U V z)^2 ≤
      K*(volume.real (JS.mix U V (1/2))-(scale U V (1/2))^n)) :
    factor U V*(err U V z)^2 ≤
      K*(|volume.real W-volume.real U|+|volume.real V-volume.real U|) := by
  have h₁ := measureReal_mono hm hw.measure_lt_top.ne (μ:=volume)
  have h₂ : volume.real U-|volume.real V-volume.real U|≤(scale U V (1/2))^n := by
    have h₃ : min (rad U) (rad V)≤scale U V (1/2) := by
      unfold scale
      linarith only [min_le_left (rad U) (rad V),min_le_right (rad U) (rad V)]
    have h₄ := pow_le_pow_left₀ (le_min (rad_pos hu).le (rad_pos hv).le) h₃ n
    rcases le_total (rad U) (rad V) with ha|ha
    · rw [min_eq_left ha,rad_pow _ hn] at h₄
      exact (sub_le_self _ (abs_nonneg _)).trans h₄
    rw [min_eq_right ha,rad_pow _ hn] at h₄
    exact (sub_le_iff_le_add.mpr (by linarith only [neg_le_abs (volume.real V-volume.real U)])).trans h₄
  exact hz.trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,le_abs_self (volume.real W-volume.real U)]) hk.le)

end Planar.NN
