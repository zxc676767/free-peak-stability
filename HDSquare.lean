import HDGamma

/-! Exact second moments and positivity used at both endpoints. -/
noncomputable section
open MeasureTheory Set
namespace Planar.HD
variable {a : ℝ} {n : ℕ} {A : Set ℝ}

theorem centered_exact (hi : ∀ k : ℕ, IntegrableOn (w k) A)
    (n : ℕ) (m : ℝ) :
    IntegrableOn (fun x => w n x * (x-m)^2) A ∧
    (∫ x in A, w n x * (x-m)^2) =
      (∫ x in A, w (n+2) x) - 2*m*(∫ x in A, w (n+1) x) + m^2*(∫ x in A, w n x) := by
  have he (x : ℝ) : w n x * (x-m)^2 =
      w (n+2) x - 2*m * w (n+1) x + m^2 * w n x := by rw [w_exp (n+1),w_exp n]; ring
  have h : IntegrableOn (fun x => w (n+2) x - 2*m * w (n+1) x) A :=
    (hi _).sub ((hi _).const_mul _)
  simp_rw [he]
  refine ⟨h.add ((hi _).const_mul _),?_⟩
  rw [integral_add h ((hi _).const_mul _),integral_sub (hi _) ((hi _).const_mul _),
    integral_const_mul,integral_const_mul]

theorem w_variance (hi : ∀ k : ℕ, IntegrableOn (w k) A)
    (hm : MeasurableSet A) (hA : A ⊆ Ioi 0)
    (hp : 0 < ∫ x in A, w n x) :
    0 ≤ (∫ x in A, w (n+2) x) / (∫ x in A, w n x) -
          ((∫ x in A, w (n+1) x) / (∫ x in A, w n x))^2 := by
  let m := (∫ x in A,w (n+1) x)/(∫ x in A,w n x)
  have h : 0 ≤ ∫ x in A, w n x * (x-m)^2 := by
    refine setIntegral_nonneg hm (fun x hx => mul_nonneg ?_ (sq_nonneg _))
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (show 0 < x from hA hx).le n)
  rw [(centered_exact hi n m).2] at h
  apply le_of_eq_of_le rfl
  exact le_trans (div_nonneg h hp.le) (le_of_eq (by unfold m;field_simp;ring))

theorem centered_total (n : ℕ) :
    (∫ x in Ioi (0:ℝ), w n x * (x-((n:ℝ)+1))^2) =
      ((n:ℝ)+1)*(n.factorial:ℝ) := by
  rw [(centered_exact w_int _ _).2,w_total,w_total,w_total,Nat.factorial_succ,
      Nat.factorial_succ]
  push_cast
  ring

end Planar.HD
