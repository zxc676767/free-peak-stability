import BCLBase

noncomputable section
open Set Filter
open scoped Topology Classical Pointwise
namespace Planar.BCL
open Dimension NP YH ICZ
variable {n : ℕ} {ι : Type*} [Fintype ι] {s c β : ℝ}
  {l : ι → Dual (n+1)} {h g m a : ι → ℝ} {x : Space (n+1)}

variable {P : ℝ} {N : ι → ℝ}

theorem cost_nonneg (hp : 0≤P) (hn : ∀ i, 0≤N i) (hm : ∀ i, 0≤m i)
    (y : ι → ℝ) : 0≤cost P N m y := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hm i) ?_
  exact add_nonneg (mul_nonneg (le_max_right _ _) hp) (mul_nonneg (le_max_right _ _) (hn i))

theorem cost_continuous (P : ℝ) (N m : ι → ℝ) : Continuous (cost P N m) := by
  unfold cost charge
  fun_prop

theorem cost_hom (P : ℝ) (N m : ι → ℝ) (r : ℝ) (hr : 0≤r) (y : ι → ℝ) :
    cost P N m (r • y)=r*cost P N m y := by
  have he (z : ℝ) : max (r*z) 0=r*max z 0 := by
    rcases le_total z 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr h),mul_zero]
    rw [max_eq_left h,max_eq_left (mul_nonneg hr h)]
  rw [cost,cost,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [charge,charge,Pi.smul_apply,smul_eq_mul,←mul_neg,he,he]
  ring

theorem cost_add (hp : 0≤P) (hn : ∀ i, 0≤N i) (hm : ∀ i, 0≤m i)
    (x y : ι → ℝ) : cost P N m (x+y) ≤ cost P N m x+cost P N m y := by
  have he (a b : ℝ) : max (a+b) 0 ≤ max a 0+max b 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [cost,cost,cost,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hm i)
  rw [charge,charge,charge,Pi.add_apply,neg_add]
  linarith only [mul_le_mul_of_nonneg_right (he (x i) (y i)) hp,
    mul_le_mul_of_nonneg_right (he (-x i) (-y i)) (hn i)]

theorem cost_single [DecidableEq ι] (P : ℝ) (N m : ι → ℝ) (i : ι) (r : ℝ) :
    cost P N m (Pi.single i r)=m i*charge P (N i) r := by
  rw [cost,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj,charge]
  simp

theorem pairing [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) :
    L y = ∑ i, L (Pi.single i 1)*y i := by
  have he : ∑ i, y i • (Pi.single i 1 : ι → ℝ) = y := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    L y = L (∑ i, y i • (Pi.single i 1 : ι → ℝ)) := congrArg L he.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem coefficients (hp : 0≤P) (hn : ∀ i, 0≤N i) (hm : ∀ i, 0≤m i)
    (L : (ι → ℝ) →L[ℝ] ℝ) (hl : ∀ y, L y≤cost P N m y) :
    ∃ a : ι → ℝ, (∀ i, a i ∈ Icc (-N i) P) ∧ ∀ y, L y = ∑ i, m i*a i*y i := by
  have hh (i : ι) : ∃ b∈Icc (-N i) P, m i*b=L (Pi.single i 1) := by
    have hu := hl (Pi.single i 1)
    have hd := hl (Pi.single i (-1))
    rw [cost_single] at hu hd
    rw [show (Pi.single i (-1) : ι → ℝ)= -Pi.single i 1 by
      ext j;by_cases h : j=i <;> simp [Pi.single_apply,h]] at hd
    simp only [map_neg,charge,neg_neg,max_eq_left zero_le_one,max_eq_right neg_one_lt_zero.le,
      zero_mul,one_mul,zero_add,add_zero] at hu hd
    rcases (hm i).eq_or_lt with h|h
    · refine ⟨0,⟨neg_nonpos.mpr (hn i),hp⟩,?_⟩
      rw [←h,zero_mul] at hu hd
      rw [mul_zero]
      linarith only [hu,hd]
    refine ⟨L (Pi.single i 1)/m i,⟨?_,?_⟩,mul_div_cancel₀ _ h.ne'⟩
    · rw [le_div_iff₀ h]
      linarith only [hd]
    rw [div_le_iff₀ h,mul_comm P]
    exact hu
  choose a ha he using hh
  refine ⟨a,ha,fun y => ?_⟩
  rw [pairing L]
  simp_rw [he]

end Planar.BCL