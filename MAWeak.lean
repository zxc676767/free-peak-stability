import MAGlobal
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.LV
open Dimension LR
variable {n : ℕ} {A B C : Set (Space n)} {X Y : Space n → Space n}


open TopologicalSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SeparableSpace H] [CompleteSpace H] {R : ℝ}

omit [SeparableSpace H] [CompleteSpace H] in
private theorem contract {v : H} (h : ‖v‖ ≤ R) (x y : H) :
    dist ⟪v,x⟫ ⟪v,y⟫ ≤ R * dist x y := by
  rw [Real.dist_eq,← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

omit [CompleteSpace H] in
private theorem diagonal (hR : 0 ≤ R) (v : ℕ → H) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ u : H, CauchySeq (fun j => ⟪v (φ j),u⟫) := by
  let x := denseSeq H
  let B (k : ℕ) := Icc (-(R*‖x k‖)) (R*‖x k‖)
  let y (j k : ℕ) := ⟪v j,x k⟫
  have hc : IsCompact {z : ℕ → ℝ | ∀ k, z k ∈ B k} :=
    isCompact_pi_infinite fun k => isCompact_Icc
  obtain ⟨z,_,φ,hφ,hz⟩ := hc.tendsto_subseq
    (x:=y) (fun j k => abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _))))
  refine ⟨φ,hφ,fun u => Metric.cauchySeq_iff.mpr ?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := denseRange_denseSeq H |>.exists_dist_lt u
    (by positivity : 0 < (ε/3)/(R+1))
  change dist u (x k) < (ε/3)/(R+1) at hk
  have hk' : R * dist u (x k) < ε/3 := by
    linarith only [(lt_div_iff₀ (by positivity : 0<R+1)).mp hk,dist_nonneg (x:=u) (y:=x k)]
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
    (tendsto_pi_nhds.mp hz k).cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have h₁ := (contract (hv (φ m)) u (x k)).trans_lt hk'
  have h₂ := (contract (hv (φ n)) u (x k)).trans_lt hk'
  have h₃ := hN m hm n hn
  change dist ⟪v (φ m),x k⟫ ⟪v (φ n),x k⟫ < ε/3 at h₃
  refine (dist_triangle _ ⟪v (φ m),x k⟫ _).trans_lt ?_
  have h₄ := dist_triangle ⟪v (φ m),x k⟫ ⟪v (φ n),x k⟫ ⟪v (φ n),u⟫
  rw [dist_comm] at h₂
  linarith only [h₁,h₂,h₃,h₄]

theorem hilbert_extract (hR : 0 ≤ R) (v : ℕ → H) (hv : ∀ j, ‖v j‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧ ‖w‖ ≤ R ∧
      ∀ u : H, Tendsto (fun j => ⟪v (φ j),u⟫) atTop (𝓝 ⟪w,u⟫) := by
  obtain ⟨φ,hφ,h⟩ := diagonal hR v hv
  choose f hf using fun u => cauchySeq_tendsto_of_complete (h u)
  let F : H →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun u z => tendsto_nhds_unique (hf (u+z)) (by
      simp only [inner_add_right]
      exact (hf u).add (hf z))
    map_smul' := fun c u => tendsto_nhds_unique (hf (c • u)) (by
      simp only [real_inner_smul_right,smul_eq_mul,RingHom.id_apply]
      exact (hf u).const_mul c) }
  have hb (u) : ‖F u‖ ≤ R*‖u‖ := by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hf u).abs (Eventually.of_forall fun j =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv (φ j)) (norm_nonneg _)))
  refine ⟨φ,(InnerProductSpace.toDual ℝ H).symm (F.mkContinuous R hb),hφ,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact F.mkContinuous_norm_le hR hb
  intro u
  rw [InnerProductSpace.toDual_symm_apply]
  exact hf u

end Planar.LV

