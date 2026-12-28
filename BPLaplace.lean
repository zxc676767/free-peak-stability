import BPRefMoment
import RefAll

/-! The reference normalizer and the Laplace transform of the independent sum and its density. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

open Center

theorem J_product (hs : 0 < 1+(n:ℝ)*s) :
    moment n (T s) 0 = (n.factorial:ℝ) /
      ∏ j ∈ Finset.Icc 1 n, (1+(j:ℝ)*s) := by
  rw [← inv_div,← normC]
  exact eq_inv_of_mul_eq_one_right (ref_mass hs)

theorem noise_exp (hu : u < 1) :
    (∫ t, Real.exp (u*t) ∂noise) = 1/(1-u) := by
  have he (t : ℝ) : Real.exp (-t)*Real.exp (u*t) = Real.exp ((u-1)*t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [noise_int,integral_Ici_eq_integral_Ioi]
  simp_rw [he]
  rw [integral_exp_mul_Ioi (sub_neg.mpr hu),mul_zero,Real.exp_zero,← neg_sub 1 u, neg_div_neg_eq]

theorem noise_exp_int (hu : u < 1) : Integrable (fun t => Real.exp (u*t)) noise := by
  by_contra h
  have he := noise_exp hu
  rw [integral_undef h] at he
  exact (one_div_pos.mpr (sub_pos.mpr hu)).ne he

theorem ref_exp_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : u < min 1 (1+(n:ℝ)*s)) :
    Integrable (fun x => Real.exp (u*W n s x)) (cube n) := by
  have hu' : u < min (1+s) (1+(n:ℝ)*s) := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine lt_min ?_ h₂
    rcases le_total 0 s with h|h
    · linarith
    · nlinarith
  refine ((all_integrable hs hu').const_mul (Real.exp (u*mu n s))).congr ?_
  filter_upwards with x
  rw [← Real.exp_add]
  congr 1; ring

theorem Z₀_exp_int (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : u < min 1 (1+(n:ℝ)*s)) :
    Integrable (fun z => Real.exp (u*Z (W n s) z)) ((cube n).prod noise) := by
  simp only [Z,mul_add,Real.exp_add]
  exact (ref_exp_int hn hs hu).mul_prod (noise_exp_int (lt_min_iff.mp hu).1)

theorem Z₀_laplace (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hu : 0 ≤ u) :
    (∫ z, Real.exp (-u*Z (W n s) z) ∂(cube n).prod noise) =
      ∏ j ∈ Finset.Icc 0 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s+u) := by
  have ha : -u < min (1+s) (1+(n:ℝ)*s) := by
    have h₁ : 0 < 1+s := by simpa using smaller hs (k:=1) hn
    exact lt_min (by linarith) (by linarith)
  have hI : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext j; simp; omega
  simp only [Z,mul_add,Real.exp_add]
  rw [integral_prod_mul (fun x => Real.exp (-u*W n s x)) (fun t => Real.exp (-u*t)),all_moment hs ha,noise_exp (by linarith : -u < 1),hI,
    Finset.prod_insert (by simp),mul_comm]
  simp only [sub_neg_eq_add,Nat.cast_zero,zero_mul,add_zero]

theorem p₀_laplace (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (hu : 0 ≤ u) :
    (∫ y, p (cube n) (W n s) y * Real.exp (-u*y)) =
      ∏ j ∈ Finset.Icc 0 n, (1+(j:ℝ)*s)/(1+(j:ℝ)*s+u) := by
  have hi := Z₀_exp_int hn hs (show -u < min 1 (1+(n:ℝ)*s) from
    lt_min (by linarith) (by linarith))
  exact (CX.weighted (W_measurable n s)
    (show Measurable (fun y : ℝ => Real.exp (-u*y)) by fun_prop) hi).trans (Z₀_laplace hn hs hu)

end Planar.BP

