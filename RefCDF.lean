import RefTrunc
import RefPrimitive
import CenterModelTail

/-! The unnormalized tilted CDF of the independent exponential sum.
Splitting off coordinate n+1 and integrating its uniform parameter
directly yields the power of T and its normalizing constant. -/
noncomputable section
open MeasureTheory Set Filter
namespace Planar.Ref
open Center

local instance cdf_unit_prob : IsProbabilityMeasure unitM := by
  constructor
  simp [unitM,Real.volume_Ioo]

variable {s : ℝ} {n : ℕ}

def normC (n : ℕ) (s : ℝ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 n, (1 + (j:ℝ)*s)) / (n.factorial : ℝ)

theorem normC_succ (n : ℕ) (s : ℝ) :
    normC (n+1) s = normC n s * ((1 + ((n:ℝ)+1)*s)/((n:ℝ)+1)) := by
  rw [normC,normC,Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1),Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,mul_comm ((n:ℝ)+1) (n.factorial:ℝ),div_mul_div_comm]

theorem joint_tail (hs : 0 < 1 + (n:ℝ)*s) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (cube n).real {x | ∀ i : Fin n, a i < -Real.log (x i) / rate s i} =
      ∏ i : Fin n, Real.exp (-rate s i * a i) := by
  apply (independent_rectangles s (fun i => Ioi (a i))).trans
  exact Finset.prod_congr rfl fun i _ => exponential_tail (rate_pos hs i) (ha i)

theorem tilted_cube_exact (hs : 0 < 1 + (n:ℝ)*s) :
    ∃ c : ℝ, c = normC n s ∧ 0 < c ∧ ∀ y : ℝ, 0 < y →
      (∫ x, trunc y (W n s x) ∂cube n) = c * T s y ^ n := by
  induction n with
  | zero =>
    refine ⟨1,by simp [normC],one_pos,fun y hy => ?_⟩
    simp [W,trunc,hy.le]
  | succ n ih =>
    have hn := smaller hs (Nat.le_succ n)
    obtain ⟨c,he,hc,hi⟩ := ih hn
    let r := 1+((n:ℝ)+1)*s
    have hr : 0 < r := by simpa [r] using hs
    refine ⟨c * (r/((n:ℝ)+1)), by rw [he,normC_succ], by positivity,fun y hy => ?_⟩
    let a := Real.exp (-r*y)
    have ha : 0 < a := Real.exp_pos _
    have hat : ∀ᵐ t ∂unitM, t ≠ a := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp
    have hcut : Ioo a 1 ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.le le_rfl
    let F := fun t => Real.exp (U r t) * T s (y-U r t)^n
    have fi := (split_integrable n s (trunc y)).mp (trunc_integrable (n+1) s y)
    rw [split_cube n s (trunc y),integral_prod _ fi]
    calc
      _ = ∫ t, (Ioo a 1).indicator (fun t => c * F t) t ∂unitM := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo,hat] with t ht hne
        change (∫ x, trunc y (W n s x + U r t) ∂cube n) = _
        rw [trunc_shift]
        rcases lt_or_gt_of_ne hne with h|h
        · have ht' : y < U r t := by
            rw [U,lt_div_iff₀ hr]
            have hh := (Real.log_lt_iff_lt_exp ht.1).mpr h
            linarith only [hh]
          rw [trunc_zero hn (sub_neg.mpr ht'),mul_zero,
            indicator_of_not_mem (show t ∉ Ioo a 1 from fun z => not_le.mpr h z.1.le)]
        · have ht' := (U_lt hr ht.1).mpr h
          rw [hi _ (sub_pos.mpr ht'),indicator_of_mem (show t ∈ Ioo a 1 from ⟨h, ht.2⟩)]
          unfold F
          ring
      _ = c * (∫ t in Ioo a 1, F t) := by
        rw [integral_indicator measurableSet_Ioo,unitM,
          Measure.restrict_restrict_of_subset hcut,integral_const_mul]
      _ = _ := by rw [show (∫ t in Ioo a 1, F t) = _ from tilted_step hr
        (show r = 1+((n:ℝ)+1)*s from rfl) hy, mul_assoc]

theorem tilted_cube (hs : 0 < 1 + (n:ℝ)*s) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y →
      (∫ x, trunc y (W n s x) ∂cube n) = c * T s y ^ n := by
  obtain ⟨c,_,hc,hi⟩ := tilted_cube_exact hs
  exact ⟨c,hc,hi⟩

theorem tilted_exact (hs : 0 < 1 + (n:ℝ)*s) :
    0 < normC n s ∧ ∀ y : ℝ, 0 < y →
      (∫ x in {x | W n s x ≤ y}, Real.exp (W n s x) ∂cube n) = normC n s * T s y ^ n := by
  obtain ⟨c,rfl,hc,hi⟩ := tilted_cube_exact hs
  exact ⟨hc,fun y hy => (trunc_integral n s y).symm.trans (hi y hy)⟩

theorem tilted (hs : 0 < 1 + (n:ℝ)*s) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y →
      (∫ x in {x | W n s x ≤ y}, Real.exp (W n s x) ∂cube n) = c * T s y ^ n := by
  obtain ⟨c,hc,hi⟩ := tilted_cube hs
  exact ⟨c,hc,fun y hy => (trunc_integral n s y).symm.trans (hi y hy)⟩

end Planar.Ref
