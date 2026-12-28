import MVFrame

/-! The coordinate chart used for the inverse theorem. The map is
defined for all real parameters, while strictly positive barycentric
coefficients guarantee an admissible, strictly concave profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar.MT.Var

variable {I : Set ℝ} {R w : ℝ → ℝ} {n k : ℕ} {η : ℕ → ℝ → ℝ}
variable {S : Index k → ℝ → ℝ} {a : Index k → ℝ}

def chart (R : ℝ → ℝ) (S : Index k → ℝ → ℝ) (a : Index k → ℝ) :=
  path R (fun j t => S j t - R t) (coeff a)

theorem chart_repr (x : Param k) :
    chart R S a x = fun t => (1 - ∑ j, coeff a j x) * R t +
      ∑ j, coeff a j x * S j t := by
  funext t
  simp only [chart,path,mul_sub,Finset.sum_sub_distrib,sub_mul,one_mul,Finset.sum_mul]
  ring

theorem Frame.strict_chart (hf : Frame I n w η k R S a) (hd : Dom I) (hr : Adm I R)
    {x : Param k} (hx : ∑ j, coeff a j x < 1) (hp : ∀ j, 0 < coeff a j x) :
    Adm I (chart R S a x) ∧ StrictConcaveOn ℝ I (chart R S a x) := by
  have hu := adm_mul (sub_nonneg.mpr hx.le) hr
  have hs (j) := adm_mul (hp j).le (hf.adm j)
  have hv := strict_mul (hp none) (hf.strict none)
  rw [chart_repr]
  refine ⟨adm_add hu (adm_sum hd hs _),?_⟩
  simp only [Fintype.sum_option] at hu ⊢
  exact hu.conc.add_strictConcaveOn (hv.add_concaveOn
    (adm_sum hd (fun i => hs (some i)) Finset.univ).conc)

theorem Frame.deriv (hf : Frame I n w η k R S a) (h : System I n w η k) (hr : Adm I R) :
    HasStrictFDerivAt (fun x => J I n w η k (chart R S a x))
      (ContinuousLinearMap.snd ℝ ℝ (Coord k)) 0 := by
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  rw [← hf.projection i]
  have hh := poly_deriv h.dom (weight_test h i) (growth h.dom hr)
    (fun j => growth_sub (growth h.dom (hf.adm j)) (growth h.dom hr)) (coeff a)
  convert hh using 1
  funext x
  apply integral_congr_ae
  filter_upwards with t
  unfold chart
  ring

end Planar.MT.Var
