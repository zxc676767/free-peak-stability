import BPBase
import BLShell
import BPArc

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BL
open Ref CX BP
variable {n : ℕ} {s a b c d k m v : ℝ} {F G D : ℝ → ℝ}

open ND Dimension
variable {f g l u : Space n → ℝ} {P : Prop}

variable {K : Set (Space n)} {x y z : Space n} {r t : ℝ}

theorem shell_compact (h : PR.Solid K) (z : Space n) (r : ℝ) :
    IsCompact (shell K z r) :=
  h.compact.image (continuous_const.add (continuous_const.smul continuous_id))

theorem model_volume (hf : Law s f) (hF : Arc s F)
    (h : PR.Model (level f) (Ioi 0) F) :
    ProfileOf f F ∧ ∀ K : Set (Space n), ∀ z, PR.Solid K →
      (∀ t > 0, level f t = shell K z (F t)) → M f * volume.real K * moment n F 0 = 1 := by
  letI := hf.sampling_prob
  have h1 (K : Set (Space n)) (z : Space n) (_hk : PR.Solid K)
      (he : ∀ t > 0, level f t = shell K z (F t)) : M f * volume.real K * moment n F 0 = 1 := by
    have ht (t : ℝ) (ht : 0 < t) : tilt (sampling f) (information f) t =
        (F t)^n / (M f * volume.real K)⁻¹ := by
      rw [tilt_info hf,he t ht,shell_vol _ _ (hF.pos t ht).le,div_inv_eq_mul]
      ring
    have e := profile_moment (info_nn hf) ht 0
    simp only [pow_zero,mul_one,p_mass _ (info_meas hf),div_inv_eq_mul] at e
    exact (mul_comm _ _).trans e.symm
  refine ⟨?_,h1⟩
  obtain ⟨z,K,hk,_,he⟩ := h
  have hp := h1 K z hk he
  intro t ht
  rw [show level f t = shell K z (F t) from he t ht,shell_vol _ _ (hF.pos t ht).le]
  have hm := (mul_ne_zero_iff.mp (hp.trans_ne one_ne_zero)).2
  apply (eq_div_iff hm).mpr
  linear_combination (F t)^n * hp

end Planar.BL
