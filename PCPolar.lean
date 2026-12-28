import PCProbe
import OAAE
import OPMass
import ORIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OP
variable {P : Dual n → ℝ} {d : ℝ}

/-- Clip only the parts of A beyond the comparison supports, leaving
half of A untouched. This works even if the comparator misses the origin. -/
def trimmed (A : Set (Space n)) (P : Dual n → ℝ) :=
  A ∩ ⋂ p : Dual n, ⋂ _ : supVal A p=1, {x | p x≤max (1/2) (P p)}

theorem trimmed_body (ha : PR.Solid A) (h₀ : 0∈interior A)
    (P : Dual n → ℝ) :
    PR.Solid (trimmed A P) ∧ 0∈interior (trimmed A P) := by
  have hk : IsCompact (trimmed A P) := ha.compact.inter_right
    (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le p.continuous continuous_const)
  have hc : Convex ℝ (trimmed A P) := ha.convex.inter
    (convex_iInter fun p => convex_iInter fun _ => convex_halfSpace_le p.toLinearMap.isLinear _)
  have hi : 0∈interior (trimmed A P) := by
    have h := mem_interior_iff_mem_nhds.mp h₀
    have h' : ∀ᶠ y in 𝓝 (0:Space n), (2:ℝ) • y∈A := by
      have hf : ContinuousAt (fun y : Space n => (2:ℝ) • y) 0 := by fun_prop
      exact hf (by simpa using h)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h,h'] with y hy hy'
    refine ⟨hy,mem_iInter.mpr fun p => mem_iInter.mpr fun hp => ?_⟩
    have hu := sup_mem ha hy' p
    rw [map_smul,smul_eq_mul,hp] at hu
    change p y ≤ max (1/2) (P p)
    exact le_max_of_le_left (by linarith only [hu])
  refine ⟨⟨hk,hc,ENNReal.toReal_pos ?_ hk.measure_lt_top.ne⟩,hi⟩
  exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨0,hi⟩)
    (measure_mono interior_subset)).ne'

theorem trimmed_cost (hn : 0<n) (ha : PR.Solid A) (h₀ : 0∈interior A)
    (hP : ∀ x∈B, ∀ p : Dual n, p x≤P p) :
    let W := trimmed A P
    Integrable (fun ω => power A ω-power W ω) (σ n) ∧
    (∫ ω, power A ω-power W ω ∂σ n)≤delta A B*n := by
  intro W
  obtain ⟨hw,h₁⟩ := trimmed_body ha h₀ P
  obtain ⟨hi,he⟩ := power_mass hn ha h₀
  obtain ⟨hj,hf⟩ := power_mass hn hw h₁
  have hsub : A \ W ⊆ A \ B := by
    intro x hx
    exact ⟨hx.1,fun h => hx.2 ⟨hx.1,mem_iInter.mpr fun p =>
      mem_iInter.mpr fun _ => le_max_of_le_right (hP x h p)⟩⟩
  have hv := measureReal_mono (μ:=volume) hsub
    ((measure_mono diff_subset).trans_lt ha.compact.measure_lt_top).ne
  rw [measureReal_diff (show W⊆A from inter_subset_left) hw.compact.measurableSet
    ha.compact.measure_lt_top.ne] at hv
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf,←sub_mul]
  exact mul_le_mul_of_nonneg_right (hv.trans (le_add_of_nonneg_right measureReal_nonneg))
    (by positivity)

end Planar.PC