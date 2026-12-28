import NJWindow
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace
namespace Planar.NJ
open Dimension LV
variable {n : ℕ} {A B C K S : Set (Space n)} {F G : Space n → Space n}
  {L : ℝ≥0} {u v x y z : Space n} {a b r t R D m τ : ℝ}

variable {U : ℕ → Set (Space n)} {H : ℕ → Space n → Space n}
   {V : Velocity n} {P : ℕ → ℝ≥0}

structure Family (K : Set (Space n)) (U : ℕ → Set (Space n))
    (H : ℕ → Space n → Space n) (V : Velocity n) (P : ℕ → ℝ≥0) (D : ℝ) : Prop where
  body : PR.Solid K
  solid : ∀ j, PR.Solid (U j)
  hd : Tendsto (fun j => hausdorffDist K (U j)) atTop (𝓝 0)
  lip : ∀ j, LipschitzWith (P j) (H j)
  bd : ∀ j, (∫ x in U j, energy (H j) x) ≤ D
  pos : 0 < D
  weak : ∀ Z : Velocity n, Tendsto (fun j => ∫ x in U j, ⟪H j x,Z x⟫)
    atTop (𝓝 (∫ x, ⟪V x,Z x⟫))

theorem top1 : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

theorem top2 : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

theorem Family.capture (h : Family K U H V P D) (hs : IsCompact S)
    (hi : S ⊆ interior K) : ∀ᶠ j in atTop, S ⊆ U j :=
  interior_capture h.body.compact h.body.nonempty h.solid h.hd hs hi

theorem Family.window_limit (h : Family K U H V P D) (hi : closedBall x r ⊆ interior K)
    (u : Space n) : ∃ b, Tendsto (fun j => ⟪u,window r (H j) x⟫) atTop (𝓝 b) := by
  let Z : Velocity n := indicatorConstLp 2 measurableSet_closedBall
    (measure_closedBall_lt_top (x:=x) (r:=r)).ne u
  have he : Z =ᵐ[volume] (closedBall x r).indicator (fun _ => u) := indicatorConstLp_coeFn
  refine ⟨_,(h.weak Z).congr' ?_⟩
  filter_upwards [h.capture (isCompact_closedBall x r) hi] with j hj
  have hc := (h.lip j).continuous.continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_closedBall x r)
  rw [window,← integral_inner hc]
  have eq : (∫ y in U j, ⟪H j y,Z y⟫) =
      ∫ y in U j, (closedBall x r).indicator (fun z => ⟪u,H j z⟫) y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=U j) he] with y hy
    rw [hy]
    by_cases ht : y∈closedBall x r
    · rw [indicator_of_mem ht,indicator_of_mem ht,real_inner_comm]
    simp [ht]
  rw [eq,setIntegral_indicator measurableSet_closedBall,inter_eq_right.mpr hj]

theorem Family.window_point (h : Family K U H V P D) (hi : closedBall x r ⊆ interior K) :
    Tendsto (fun q : ℕ × ℕ => ‖window r (H q.1) x-window r (H q.2) x‖^2)
      atTop (𝓝 0) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  simp_rw [← e.sum_sq_norm_inner]
  conv_rhs => rw [show (0:ℝ) = ∑ _ : Fin n, (0:ℝ) by simp]
  refine tendsto_finset_sum _ ?_
  intro i _
  obtain ⟨b,hb⟩ := h.window_limit hi (e i)
  simp_rw [inner_sub_right]
  simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    using (((hb.comp top1).sub (hb.comp top2)).norm.pow 2)

end Planar.NJ

