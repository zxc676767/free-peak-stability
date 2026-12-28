import CenteredInformation
import RefAll
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The density form of Remark 8.3 with no order or moment premise.
The proof also works for nonpositive s up to the smallest rate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.ND
open Dimension CX Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Law.information_order (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    ConvexOrder (sampling f) (fun x => information f x - ∫ y, information f y ∂sampling f)
      (cube n) (fun x => W n s x - mu n s) :=
  (h.centered hn hs).2.2.2.1

theorem Law.exponential (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) :
    let m := ∫ x, information f x ∂sampling f
    Integrable (fun x => Real.exp (α*(information f x-m))) (sampling f) ∧
    (∫ x, Real.exp (α*(information f x-m)) ∂sampling f) ≤
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  letI := h.sampling_prob
  exact Ref.all_bound (h.moments hn hs).1 hs ha (h.information_order hn hs)

theorem strict_exp (ha : α ≠ 0) :
    StrictConvexOn ℝ univ (fun t : ℝ => Real.exp (α*t)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha' hb he
  have hl := strictConvexOn_exp.2 (mem_univ (α*x)) (mem_univ (α*y))
    (mt (mul_left_cancel₀ ha) hxy) ha' hb he
  simp only [smul_eq_mul] at hl ⊢
  rw [show α*(a*x+b*y) = a*(α*x)+b*(α*y) by ring]
  exact hl

theorem Law.exp_strict (h : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (ha : α < min (1+s) (1+(n:ℝ)*s)) (ha' : α ≠ 0)
    (hd : (∫ x, information f x ∂sampling f) < mu n s) :
    let m := ∫ x, information f x ∂sampling f
    (∫ x, Real.exp (α*(information f x-m)) ∂sampling f) <
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  rw [← Ref.all_centered hs ha]
  exact ((h.centered hn hs).2.2.2.2.2 (sub_pos.mpr hd)).1 _ (strict_exp ha')
    (h.exponential hn hs ha).1 (Ref.all_integrable hs ha)

end Planar.ND
namespace Planar.Dimension
open Center
variable {n : ℕ} {s α : ℝ} {f : Space n → ℝ}

theorem Density.remark83 (h : Density s f) (hn : 0 < n) (hs : 0 < s) (ha : α < 1+s) :
    let m := ∫ x, information f x ∂sampling f
    Integrable (fun x => Real.exp (α*(information f x-m))) (sampling f) ∧
    (∫ x, Real.exp (α*(information f x-m)) ∂sampling f) ≤
      Real.exp (-α*mu n s) * ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s-α) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1+s ≤ 1+(n:ℝ)*s := by nlinarith
  exact (ND.of_density hs h).exponential hn (by positivity) (lt_min ha (ha.trans_le hl))

end Planar.Dimension
