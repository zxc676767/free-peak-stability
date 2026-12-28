import MKLinear
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! One-sided derivative at the left endpoint and the exact endpoint ratios of the transformed tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.MT

variable {I : Set ℝ} {k : ℕ} {f g h R : ℝ → ℝ} {x y a b α β : ℝ}

variable {i : ℕ} {w : ℝ → ℝ} {η : ℕ → ℝ → ℝ} {μ : Measure ℝ}

theorem H_right_derivative (hd : Dom I) (hg : ContinuousOn g I)
    (hi : IntegrableOn (fun t => (1+t)*|g t|) I) :
    HasDerivWithinAt (H I g) (∫ t in I, g t) (Ici 0) 0 := by
  obtain ⟨x,hx⟩ := hd.nonempty
  have hs : I ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨x,hd.pos _ hx,fun _ ht => hd.lower hx ht.1 ht.2⟩
  obtain ⟨h₀,h₁⟩ := H_regular hd hg hi
  have hd' : DifferentiableOn ℝ (H I g) I :=
    fun t ht => (h₀.diff t ht).differentiableAt.differentiableWithinAt
  refine hasDerivWithinAt_Ici_of_tendsto_deriv hd' h₀.cont.continuousAt.continuousWithinAt hs ?_
  rw [← H₁_origin hd]
  refine (h₁.cont.continuousWithinAt).congr' ?_
  filter_upwards [hs] with t ht
  exact (h₀.diff t ht).deriv.symm

theorem dual_left_derivative (h : System I 1 w η k) (hi : i ≤ k) :
    dualTests I w η i 0 =
      derivWithin (H I (fun t => η i t*w t)) (Ici 0) 0 /
      derivWithin (H I w) (Ici 0) 0 := by
  rw [(H_right_derivative h.dom ((h.cont i hi).mul h.wc) (test_weight h hi)).derivWithin
      (uniqueDiffOn_Ici _ _ left_mem_Ici),
    (H_right_derivative h.dom h.wc (unit_weight h)).derivWithin (uniqueDiffOn_Ici _ _ left_mem_Ici)]
  exact (dual_endpoints h.dom w η i).1

theorem dual_last_limit (h : System I 1 w η k) (hi : i ≤ k) :
    Tendsto (fun a => H I (fun t => η i t*w t) a / H I w a)
      atTop (𝓝 (dualTests I w η i (lastPoint I))) := by
  rw [(dual_endpoints h.dom w η i).2]
  exact (H_limit h.dom ((h.cont i hi).mul h.wc) (test_weight h hi)).div
    (H_limit h.dom h.wc (unit_weight h)) (right_mass_pos h).ne'

end Planar.MT

