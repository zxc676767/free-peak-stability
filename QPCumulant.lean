import QPSubsequence
import QPRatio

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {p : Family}

theorem normalized_third {P : Measure SeqR} (g : Series P p) (n : ℕ) :
    (∫ x, x^3 ∂laws P p n) = thirdN P p n / (Real.sqrt (varN P p n))^3 := by
  unfold laws stdLaw
  rw [integral_map (g.density n).std_meas.aemeasurable (by fun_prop)]
  simp only [std,div_pow,integral_div,thirdN,thirdMoment,varN]

theorem third_convergence (h : Rate r β) (g : Series (process r β) p) :
    Tendsto (fun j => ∫ x, x^3 ∂laws (process r β) p (indices r j))
      atTop (𝓝 (-(QB.v r β)^3/135)) := by
  apply h.third_limit.congr'
  filter_upwards with j
  obtain ⟨hv,ht,_⟩ := endpoint h j (g.density _)
  rw [normalized_third g,thirdN,varN,indices,hv,ht]
  rfl

theorem remark (h : Rate r β) (g : Series (process r β) p) :
    ∃ z : ℝ, z < 0 ∧ Tendsto
      (fun j => thirdN (process r β) p (indices r j)/(Real.sqrt (indices r j))^3)
      atTop (𝓝 z) := by
  have hp := h.v_pos
  refine ⟨_,mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (neg_neg_of_pos (pow_pos hp 3)) (by norm_num)) (pow_pos (Real.sqrt_pos.mpr h.pos) 3),
    cumulant h ?_⟩
  exact fun j => (endpoint h j (g.density _)).2.1

theorem third_not_small (h : Rate r β) (g : Series (process r β) p) :
    ¬ Tendsto (fun n => thirdN (process r β) p n / (Real.sqrt n)^3) atTop (𝓝 0) := by
  intro hzero
  obtain ⟨z,hz,hlim⟩ := remark h g
  exact hz.ne (tendsto_nhds_unique hlim (hzero.comp (indices_strict h.r_pos).tendsto_atTop))

end Planar.QP
