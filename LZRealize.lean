import LZBody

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
/-- The auxiliary cutoff is strictly inactive, even when K has corners. -/
theorem inactive (hc : Convex ℝ K) (hi : (0:E)∈interior K)
    (hR : 0<R) (hδ : 0<δ) (hsmall : δ*A<1/2)
    (hsub : K ⊆ closedBall 0 (R/3))
    (hbound : ∀ p∈bodyPolar K, ∀ x∈closedBall 0 R, |b p x| ≤ A)
    {y : E} (hy : y∈wulff K R δ b) : ‖y‖ < R := by
  have h : (1/2:ℝ) • y ∈ interior K := by
    by_contra hz
    obtain ⟨p,hp,he,_⟩ := touch hc hi hz
    rw [map_smul,smul_eq_mul] at he
    have hb := (abs_le.mp (hbound p hp y (mem_closedBall_zero_iff.mpr hy.1))).2
    linarith only [he,hy.2 p hp,hsmall,mul_le_mul_of_nonneg_left hb hδ.le]
  have hn := mem_closedBall_zero_iff.mp (hsub (interior_subset h))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hn
  linarith only [hn,hR]

variable [MeasurableSpace E] {μ : Measure E}

/-- Existence of a perturbed profile with a truly active polar constraint
at every boundary point. -/
theorem realize (G : LD.Profile μ) (R A δ : ℝ) (b : (E →L[ℝ] ℝ) → E → ℝ)
    (hR : 0<R) (hδ : 0<δ) (_hA : 0≤A) (hsmall : δ*A<1/2)
    (hsub : G.body ⊆ closedBall 0 (R/3))
    (hconc : ∀ p∈bodyPolar G.body, ConcaveOn ℝ (closedBall 0 R) (b p))
    (hcont : Continuous (Function.uncurry b))
    (hbound : ∀ p∈bodyPolar G.body, ∀ x∈closedBall 0 R, |b p x| ≤ A) :
    ∃ H : LD.Profile μ, H.body=wulff G.body R δ b ∧ Perturb G H A δ b := by
  have hz : (0:E) ∈ interior (wulff G.body R δ b) := by
    apply strict_interior G.hi hcont (by simpa using hR)
    intro p hp
    have hb := (abs_le.mp (hbound p hp 0 (mem_closedBall_self hR.le))).1
    rw [map_zero]
    linarith only [mul_le_mul_of_nonneg_left hb hδ.le,hsmall]
  let H := LD.ofBody μ (convex hδ hconc) hz (compact hcont)
  refine ⟨H,rfl,fun y hy => hy.2,?_,fun y hy p hp =>
    hbound p hp y (mem_closedBall_zero_iff.mpr hy.1)⟩
  intro y hy hn
  have ht := inactive G.hc G.hi hR hδ hsmall hsub hbound hy
  by_contra! he
  exact hn (strict_interior G.hi hcont ht (fun p hp =>
    lt_of_le_of_ne (hy.2 p hp) (he p hp)))

end Planar.LZ
