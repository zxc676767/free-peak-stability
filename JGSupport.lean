import JGDensity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JG
open QP JH
variable {k n m : ℕ} {a b x y t : ℝ}

theorem S_nonneg {x : Vec k} (hx : 0 ≤ x) : 0 ≤ S k x :=
  Finset.sum_nonneg fun i _ => hx i

theorem F_neg (k : ℕ) (ha : a < 0) : JH.F k a = 0 := by
  have h : (raw k) {z | S k z ≤ a} = 0 := by
    have he : ∀ᵐ x ∂raw k, a < S k x := (raw_nn k).mono fun x hx => ha.trans_le (S_nonneg hx)
    simpa only [not_lt] using ae_iff.mp he
  rw [JH.F,Measure.real,h,ENNReal.toReal_zero]

theorem law_support (hn : 0 < n) (h : k ≤ n) :
    ∀ᵐ x ∂law h, S k x ∈ Icc (0:ℝ) n := by
  filter_upwards [law_nn hn h,tail_pos hn h] with x hx hp
  refine ⟨S_nonneg hx,le_of_not_gt ?_⟩
  intro h
  exact hp.ne' (F_neg _ (sub_neg.mpr h))

theorem S_power_int (hn : 0 < n) (h : k ≤ n) (j : ℕ) :
    Integrable (fun x => S k x ^ j) (law h) := by
  letI := law_prob hn h
  refine (integrable_const ((n:ℝ)^j)).mono' ((S_meas _).pow_const _).aestronglyMeasurable ?_
  filter_upwards [law_support hn h] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_pow_left₀ hx.1 hx.2 j

theorem sum_int (hn : 0 < n) (h : k ≤ n) : Integrable (S k) (law h) := by
  simpa using S_power_int hn h 1

end Planar.JG
