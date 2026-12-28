import BAVMark
import BAPWindow

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAV
open Dimension ND NP NJ Ref
variable {m n : ℕ} {s ε η τ y : ℝ} {K P : Set (Space n)} {p : Space n}

open BAP

theorem local_facet (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1) :
    (0:Space n)∈interior {x | total n x≤0 → x∈NJ.center (cut n ε) (mark n ε)} := by
  apply mem_interior_iff_mem_nhds.mpr
  have hp := mark_coord hn hε
  have hi : ∀ᶠ x : Space n in 𝓝 0, ∀ i, axis i (mark n ε+x) ∈ Ioo (-1:ℝ) 1 := by
    apply eventually_all.mpr
    intro i
    have ht : Continuous (fun x => axis i (mark n ε+x)) :=
      (axis i).continuous.comp (continuous_const.add continuous_id)
    refine (ht.tendsto 0).eventually (isOpen_Ioo.mem_nhds ?_)
    rw [add_zero,axis_apply,mark,corner_apply]
    exact ⟨neg_one_lt_zero.trans hp.1,hp.2⟩
  have ht := (total n).continuous.tendsto 0
  rw [map_zero] at ht
  have hq := width_pos hn hε
  filter_upwards [hi,ht.eventually_const_lt (neg_neg_of_pos hq)] with x hx ht'
  intro hl
  change mark n ε+x∈cut n ε
  refine ⟨fun i => Ioo_subset_Icc_self (hx i),?_⟩
  change |total n (mark n ε+x)|≤_
  rw [map_add,mark_total hn,abs_le]
  exact ⟨by linarith only [ht',hq],by linarith only [hl]⟩

theorem patch (hn : 1<n+1) (hε : ε∈Ioo (0:ℝ) 1) :
    ∃ (e : NI.Chart n) (z a : ℝ), 0<z ∧ 0<a ∧
      (∀ x, (e x).1=total (n+1) x) ∧ Jacobian e z ∧
      window e (closedBall 0 a) a ⊆
        interior {x | (e x).1≤0 → x∈NJ.center (cut (n+1) ε) (mark (n+1) ε)} := by
  have hne : total (n+1) ≠ 0 := by
    intro h
    have hh := mark_total hn ε
    rw [h,ContinuousLinearMap.zero_apply] at hh
    exact (width_pos hn hε).ne hh
  obtain ⟨e,he,z,hz,hz'⟩ := NI.chart_exists hne
  let U := {x | (e x).1≤0 → x∈NJ.center (cut (n+1) ε) (mark (n+1) ε)}
  have h₀ : 0∈interior U := by
    unfold U
    simp_rw [he]
    exact local_facet hn hε
  have h₁ : e.symm ⁻¹' interior U ∈ 𝓝 (0:ND.Split n) :=
    (isOpen_interior.preimage e.symm.continuous).mem_nhds (by simpa)
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp h₁
  refine ⟨e,z,a/2,hz,half_pos ha,he,hz',?_⟩
  intro x hx
  change (e x).1∈Icc (-(a/2)) (a/2) ∧ (e x).2∈closedBall 0 (a/2) at hx
  have he' : e x ∈ ball (0:ND.Split n) a := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(mem_closedBall.mp hx.2).trans_lt (half_lt_self ha)⟩
    rw [Real.dist_eq,Prod.fst_zero,sub_zero]
    exact (abs_le.mpr hx.1).trans_lt (half_lt_self ha)
  have hi : e.symm (e x)∈interior U := ha' he'
  rwa [e.symm_apply_apply] at hi

end Planar.BAV