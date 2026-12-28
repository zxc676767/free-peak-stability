import BDDGauge
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDD
open Dimension ND Ref
variable {n : ℕ} {s a B V C d β r δ y : ℝ} {K : Set (Space n)} {z : Space n}
  {f : Space n → ℝ} {G : ℕ → Space n → ℝ} {W : ℕ → Set (Space n)}
  {p : ℕ → Space n} {D : ℕ → ℝ} {P Q : ℝ → ℝ}

def extra (n : ℕ) (β V d : ℝ) := Real.exp 1*max β 0^n*d^(n-1)*V

theorem point (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hk : PR.Solid K) (h₀ : 0∈K) (hv : volume.real K≤V) (z : Space n)
    (hd : 0<d) (hx : β*d∈Icc (T (-s) (-1)) (T (-s) 1)) :
    IntegrableOn (pos s β f K z d) (Ioi 0) ∧
    IntegrableOn (neg s β f K z d) (Ioi 0) ∧
    FP.dist s f/d ≤ M f * (max
      (∫ y in Ioi 0, pos s β f K z d y)
      (∫ y in Ioi 0, neg s β f K z d y) + extra n β V d) := by
  obtain ⟨δ,hδ,he⟩ := intermediate_value_Icc (show (-1:ℝ)≤1 by norm_num)
    (T_continuous (-s)).continuousOn hx
  have hg := gauge hn hs hf hk h₀ z zero_lt_one hδ.2
  dsimp only at hg
  rw [he,one_mul] at hg
  refine ⟨hg.1.div_const d,hg.2.1.div_const d,?_⟩
  refine (div_le_div_of_nonneg_right hg.2.2 hd.le).trans ?_
  unfold pos neg extra
  rw [mul_div_assoc,add_div,←max_div_div_right hd.le,integral_div,integral_div]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hf.M_eq.1.le
  rw [show max (β*d) 0=max β 0*d by rw [max_mul_of_nonneg _ _ hd.le,zero_mul],
    mul_pow,show d^n=d^(n-1)*d by rw [←pow_succ,Nat.sub_add_cancel hn],
    ←mul_assoc,←mul_assoc,mul_right_comm _ d (volume.real K),mul_div_cancel_right₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_max_right _ _) _)) (pow_pos hd _).le)

theorem small (hn : 1<n) (hd' : Tendsto D atTop (𝓝 0)) (s β V : ℝ) :
    (∀ᶠ j in atTop, β*D j∈Icc (T (-s) (-1)) (T (-s) 1)) ∧
    Tendsto (fun j => extra n β V (D j)) atTop (𝓝 0) := by
  have h₁ : T (-s) (-1)<0 :=
    ((T_strict (-s)) (show (-1:ℝ)<0 by norm_num)).trans_eq (T_zero _)
  have h₂ := T_pos (-s) zero_lt_one
  have h₃ := hd'.const_mul β
  rw [mul_zero] at h₃
  refine ⟨h₃.eventually (Icc_mem_nhds h₁ h₂),?_⟩
  simpa only [zero_pow (show n-1≠0 by omega),mul_zero,zero_mul] using
    (((hd'.pow (n-1)).const_mul (Real.exp 1*max β 0^n)).mul_const V)

end Planar.BDD
