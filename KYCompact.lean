import JDFinite
import Mathlib.MeasureTheory.Measure.SeparableMeasure
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.KY
open Planar.JD Planar.JD.Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


/-- Simultaneous convergence against every integrable observable. -/
def WeakStar (μ : Measure Ω) (L : ℕ → Test Ω) (l : Test Ω) :=
  ∀ u : Lp ℝ 1 μ, Tendsto (fun j => (L j).eval μ u) atTop (𝓝 (l.eval μ u))

theorem contract (l : Test Ω) (u v : Lp ℝ 1 μ) :
    dist (l.eval μ u) (l.eval μ v) ≤ dist u v := by
  rw [Real.dist_eq,← map_sub,dist_eq_norm]
  exact l.bound _

theorem WeakStar.moving {L : ℕ → Test Ω} {l : Test Ω} (h : WeakStar μ L l)
    {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => (L j).eval μ (u j)) atTop (𝓝 (l.eval μ v)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos he),
    Metric.tendsto_nhds.mp (h v) _ (half_pos he)] with j hj hj'
  exact lt_of_le_of_lt (dist_triangle _ ((L j).eval μ v) _)
    (by linarith only [hj,hj',contract (L j) (u j) v])

theorem WeakStar.moving_integral {L : ℕ → Test Ω} {l : Test Ω} (h : WeakStar μ L l)
    {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => ∫ x, (L j).f x * u j x ∂μ) atTop
      (𝓝 (∫ x, l.f x * v x ∂μ)) := h.moving hu

private theorem diagonal [SeparableSpace (Lp ℝ 1 μ)] (L : ℕ → Test Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ u : Lp ℝ 1 μ, CauchySeq (fun j => (L (φ j)).eval μ u) := by
  let x := denseSeq (Lp ℝ 1 μ)
  let B (k : ℕ) := Icc (-‖x k‖) ‖x k‖
  let y (j k : ℕ) := (L j).eval μ (x k)
  have hc : IsCompact {z : ℕ → ℝ | ∀ k, z k ∈ B k} :=
    isCompact_pi_infinite fun k => isCompact_Icc
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq
    (x:=y) (fun j k => abs_le.mp ((L j).bound (x k)))
  refine ⟨φ,hφ,fun u => Metric.cauchySeq_iff.mpr ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := denseRange_denseSeq (Lp ℝ 1 μ) |>.exists_dist_lt u
    (by positivity : 0 < ε/3)
  change dist u (x k) < ε/3 at hk
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
    (tendsto_pi_nhds.mp hz k).cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have h₁ := (contract (L (φ m)) u (x k)).trans_lt hk
  have h₂ := (contract (L (φ n)) u (x k)).trans_lt hk
  have h₃ := hN m hm n hn
  change dist ((L (φ m)).eval μ (x k)) ((L (φ n)).eval μ (x k)) < ε/3 at h₃
  refine (dist_triangle _ ((L (φ m)).eval μ (x k)) _).trans_lt ?_
  have h₄ := dist_triangle ((L (φ m)).eval μ (x k)) ((L (φ n)).eval μ (x k))
    ((L (φ n)).eval μ u)
  rw [dist_comm] at h₂
  linarith only [h₁,h₂,h₃,h₄]

/-- Sequential weak-star compactness of bounded measurable tests on a
finite separable measure space. In particular, this applies to every
finite measure on a countably generated measurable space. -/
theorem extract [IsFiniteMeasure μ] [IsSeparable μ] (L : ℕ → Test Ω) :
    ∃ (φ : ℕ → ℕ) (l : Test Ω), StrictMono φ ∧ WeakStar μ (L ∘ φ) l := by
  letI : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨φ,hφ,h⟩ := diagonal (μ:=μ) L
  choose f hf using fun u => cauchySeq_tendsto_of_complete (h u)
  let F : Lp ℝ 1 μ →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun u v => tendsto_nhds_unique (hf (u+v)) (by
      simp only [map_add]
      exact (hf u).add (hf v))
    map_smul' := fun c u => tendsto_nhds_unique (hf (c • u)) (by
      simp only [map_smul,smul_eq_mul,RingHom.id_apply]
      exact (hf u).const_mul c) }
  have hb (u) : |F u| ≤ ‖u‖ :=
    le_of_tendsto (hf u).abs (Eventually.of_forall fun j => (L (φ j)).bound u)
  obtain ⟨l,hl⟩ := represent (F.mkContinuous 1 (by intro u; simpa using hb u)) hb
  refine ⟨φ,l,hφ,fun u => ?_⟩
  rw [hl]
  exact hf u

end Planar.KY

