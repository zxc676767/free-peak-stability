import LYBase

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LZ
open KY LY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "D" => E →L[ℝ] ℝ
variable {K : Set E} {R A δ : ℝ} {b : (E →L[ℝ] ℝ) → E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem closed (hcont : Continuous (Function.uncurry b)) :
    IsClosed (wulff K R δ b) := by
  have he : wulff K R δ b = {x : E | ‖x‖ ≤ R} ∩
      ⋂ p ∈ bodyPolar K, {x : E | p x ≤ 1+δ*b p x} := by
    ext x
    simp only [wulff,mem_inter_iff,mem_setOf_eq,mem_iInter]
  rw [he]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_biInter ?_)
  intro p _
  have hc : Continuous (b p) := hcont.comp (continuous_const.prodMk continuous_id)
  exact isClosed_le p.continuous (continuous_const.add (continuous_const.mul hc))

theorem compact (hcont : Continuous (Function.uncurry b)) :
    IsCompact (wulff K R δ b) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (closed hcont)
    (fun _ h => mem_closedBall_zero_iff.mpr h.1)

omit [FiniteDimensional ℝ E] in
theorem convex (hδ : 0<δ)
    (hconc : ∀ p∈bodyPolar K, ConcaveOn ℝ (closedBall 0 R) (b p)) :
    Convex ℝ (wulff K R δ b) := by
  intro x hx y hy a d ha hd he
  have hx' := mem_closedBall_zero_iff.mpr hx.1
  have hy' := mem_closedBall_zero_iff.mpr hy.1
  refine ⟨mem_closedBall_zero_iff.mp
    ((convex_closedBall _ _) hx' hy' ha hd he),?_⟩
  intro p hp
  have h := (hconc p hp).2 hx' hy' ha hd he
  simp only [smul_eq_mul] at h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx.2 p hp) ha,
    mul_le_mul_of_nonneg_left (hy.2 p hp) hd,mul_le_mul_of_nonneg_left h hδ.le,he]

theorem strict_interior (hK : (0:E)∈interior K)
    (hcont : Continuous (Function.uncurry b)) {y : E}
    (hn : ‖y‖ < R) (hs : ∀ p∈bodyPolar K, p y < 1+δ*b p y) :
    y∈interior (wulff K R δ b) := by
  let U := {z : (E →L[ℝ] ℝ) × E | z.1 z.2 < 1+δ*b z.1 z.2}
  have ho : IsOpen U := isOpen_lt (continuous_fst.clm_apply continuous_snd)
    (continuous_const.add (continuous_const.mul hcont))
  have hu : bodyPolar K ×ˢ {y} ⊆ U := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change x = y at hx
    subst x
    exact hs p hp
  obtain ⟨V,W,_,hw,hv,hy,ht⟩ :=
    generalized_tube_lemma (bodyPolar_compact hK) isCompact_singleton ho hu
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hw.mem_nhds (hy (mem_singleton y)),
    continuous_norm.continuousAt.eventually_lt_const hn] with x hx h
  exact ⟨h.le,fun p hp =>
    (show p x < 1 + δ * b p x from ht (show (p,x)∈V ×ˢ W from ⟨hv hp,hx⟩)).le⟩

end Planar.LZ
