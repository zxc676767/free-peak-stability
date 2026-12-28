import CXRigid
import RefAllOptimal
/-! Full equality criterion at the density level, including uniqueness
of the mode and simultaneous equality on the whole moment interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

open Ref
open scoped Topology

theorem LinearLevels.unique {z w : Space n} (hl : LinearLevels s f z)
    (h : Law s f) (hw : f w = M f) : w = z := by
  obtain ⟨R,hR⟩ := (h.level_compact 1).isBounded.subset_closedBall z
  have hc : Continuous (fun t => T s t / T s 1 * R) :=
    ((T_continuous s).div_const _).mul continuous_const
  have ht : Tendsto (fun t => T s t / T s 1 * R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [T_zero,zero_div,zero_mul] using
      (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht1
  have hw' : w ∈ level f t := by
    change M f * Real.exp (-t) ≤ f w
    rw [hw]
    exact mul_le_of_le_one_right h.M_eq.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht)))
  rw [hl.2 t 1 ht ht1] at hw'
  obtain ⟨u,hu,e⟩ := hw'
  have hr := (div_pos (T_pos s ht) (T_pos s zero_lt_one)).le
  have he : w-z = (T s t/T s 1) • (u-z) := by
    rw [← e,hom,smul_sub,sub_smul,one_smul]
    abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hR hu) hr

theorem Law.linear_iff (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (∫ x,information f x ∂sampling f) = mu n s ↔ ∃! z, LinearLevels s f z := by
  constructor
  · intro he
    obtain ⟨z,hz⟩ := h.attained
    have hl := h.linear_of_mean hn hs he hz
    exact ⟨z,hl,fun _ hw => hl.unique h hw.1⟩
  · rintro ⟨_,hz,_⟩
    exact h.mean_of_linear hn hs hz

theorem Law.exponential_equality (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    (∫ x,test f α x ∂sampling f) =
      Real.exp (-α*mu n s) * (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α)) ↔
    α = 0 ∨ ∃! z, LinearLevels s f z := by
  unfold test
  rw [h.exp_eq_iff hn hs ha,h.linear_iff hn hs]

theorem Law.propagate (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) (hne : α ≠ 0)
    (he : (∫ x,test f α x ∂sampling f) =
      Real.exp (-α*mu n s) * (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α))) :
    (∃! z, f z = M f) ∧
    (sampling f).map (information f) = (cube n).map (W n s) ∧
    (∀ a, a < min (1+s) (1+(n:ℝ)*s) →
      (∫ x,test f a x ∂sampling f) =
        Real.exp (-a*mu n s) * (∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-a))) := by
  have hl := ((h.exponential_equality hn hs ha).mp he).resolve_left hne
  refine ⟨?_,(h.mean_iff_map hn hs).mp ((h.linear_iff hn hs).mpr hl),
    fun _ hb => (h.exponential_equality hn hs hb).mpr (Or.inr hl)⟩
  obtain ⟨z,hz,_⟩ := hl
  exact ⟨z,hz.1,fun _ hw => hz.unique h hw⟩

end Planar.ND
