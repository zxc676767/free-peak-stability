import JIProduct

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

theorem product_formula (x : Space n) : productExp n x =
    ∏ i, (Ici 0).indicator (fun t : ℝ => Real.exp (-t)) (x i) := by
  by_cases h : 0 ≤ coord n x
  · have hx (i : Fin n) : 0 ≤ x i := h i
    simp only [productExp,JG.ex,if_pos h,JH.S,← Finset.sum_neg_distrib,Real.exp_sum,
      indicator_of_mem (mem_Ici.mpr (hx _))]
    rfl
  rw [productExp,JG.ex,if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i)
    (indicator_of_not_mem (show x i ∉ Ici 0 from hi) _)).symm

theorem product_peak (n : ℕ) : M (productExp n) = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0,?_⟩,?_⟩
  · simp [product_formula]
  rintro _ ⟨x,rfl⟩
  rw [productExp,JG.ex]
  split
  next h =>
    rw [Real.exp_le_one_iff,neg_nonpos]
    exact Finset.sum_nonneg fun i _ => h i
  exact zero_le_one

theorem product_info (n : ℕ) :
    (sampling (productExp n)).map (information (productExp n)) = (QP.raw n).map (JH.S n) := by
  rw [← (product_measure n).map_eq,Measure.map_map (JH.S_meas n) (coord n).measurable]
  apply Measure.map_congr
  rw [EventuallyEq,sampling,ae_withDensity_iff (product_law n).usc.measurable.ennreal_ofReal]
  filter_upwards with x hx
  have hp : 0 < productExp n x := by
    by_contra! h
    exact hx (ENNReal.ofReal_eq_zero.mpr h)
  rw [information,product_peak,productExp,JG.ex,if_pos ((product_pos _).mp hp),
    one_div,Real.log_inv,Real.log_exp,neg_neg]
  rfl

/-- Log-concave entropy and varentropy bounds, realized simultaneously by
independent rate-one exponentials in the original Euclidean space. -/
theorem sharp (hn : 0 < n) :
    (∀ f : Space n → ℝ, Law 0 f → mean f ≤ n ∧ variance f ≤ n) ∧
    Law 0 (productExp n) ∧ M (productExp n) = 1 ∧
    MeasurePreserving (coord n) (sampling (productExp n)) (QP.raw n) ∧
    mean (productExp n) = n ∧ variance (productExp n) = n := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have hf := product_law n
  have he := (hf.mean_iff_map hn hs).2 ((product_info n).trans (JH.S_cube n))
  exact ⟨fun f h => ⟨(h.moments hn hs).2.2.trans_eq (mu_log _),
    (h.var_sharp hn hs).1.trans_eq (sigma_log _)⟩,hf,product_peak n,product_measure n,
    he.trans (mu_log _),((hf.var_sharp hn hs).2.mpr he).trans (sigma_log _)⟩

end Planar.JI
