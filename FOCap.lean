import BLGauges
import PRUpper

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.FO
open Dimension ND BP BL Ref
variable {f g : Space 1 → ℝ} {x z : Space 1} {m a b c u v t y : ℝ}

variable {K : Set (Space 1)}
def cap (m c : ℝ) (K : Set (Space 1)) (z x : Space 1) :=
  min m (exponentialGauge (m*Real.exp c) K z x)

theorem cap_level (hm : 0 < m) (hc : 0 ≤ c) (hk : PR.Solid K) (h₀ : 0 ∈ K)
    (ht : 0 < t) : {x | m*Real.exp (-t) ≤ cap m c K z x} = shell K z (t+c) := by
  have hp := mul_pos hm (Real.exp_pos c)
  have hl : m*Real.exp (-t) ≤ m :=
    mul_le_of_le_one_right hm.le (Real.exp_le_one_iff.mpr (by linarith))
  ext x
  rw [mem_setOf_eq,cap,le_min_iff,and_iff_right hl,
    show m*Real.exp (-t) = m*Real.exp c*Real.exp (-(t+c)) by
      rw [mul_assoc,← Real.exp_add,show c+ -(t+c) = -t by ring],
    gauge_level hp hk h₀ (add_pos_of_pos_of_nonneg ht hc)]

theorem cap_peak (hm : 0 < m) (hc : 0 ≤ c) (hk : PR.Solid K) (h₀ : 0 ∈ K) (z) :
    M (cap m c K z) = m := by
  have he : cap m c K z z = m := by
    rw [cap,(gauge_peak (mul_pos hm (Real.exp_pos c)) hk h₀ z).1,
      min_eq_left (le_mul_of_one_le_right hm.le (Real.one_le_exp_iff.mpr hc))]
  refine IsGreatest.csSup_eq ⟨⟨z,he⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact min_le_left _ _

theorem cap_usc (hm : 0 < m) (hk : PR.Solid K) (h₀ : 0 ∈ K) (z) (c : ℝ) :
    UpperSemicontinuous (cap m c K z) := by
  have h := gauge_usc (mul_pos hm (Real.exp_pos c)) hk h₀ z
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  by_cases ha : a ≤ m
  · simpa only [show cap m c K z ⁻¹' Ici a =
          exponentialGauge (m*Real.exp c) K z ⁻¹' Ici a by
            ext x; simp [cap,ha]] using
      (upperSemicontinuous_iff_isClosed_preimage.mp h a)
  simp [show cap m c K z ⁻¹' Ici a = ∅ from eq_empty_of_forall_not_mem
    (fun x hx => ha (le_trans hx (min_le_left _ _)))]

theorem cap_shape (hm : 0 < m) (hk : PR.Solid K) (h₀ : 0 ∈ K) (z) (c : ℝ) :
    ConcaveOn ℝ (positive (cap m c K z)) (fun x => Real.log (cap m c K z x)) := by
  let f := exponentialGauge (m*Real.exp c) K z
  have hh : ConcaveOn ℝ (positive f) (fun x => Real.log (f x)) :=
    (PR.shape_of_cost (gauge_cost (mul_pos hm (Real.exp_pos c)) hk h₀)).2.1 rfl
  have he : positive (cap m c K z) = positive f := by
    ext x; simp [cap,positive,f,hm]
  rw [he]
  refine ⟨hh.1,?_⟩
  intro x hx y hy a b ha hb hab
  have hl (w : Space 1) (hw : w ∈ positive f) : 0 < cap m c K z w :=
    lt_min hm hw
  have hu (w : Space 1) (hw : w ∈ positive f) :
      Real.log (cap m c K z w) ≤ Real.log m :=
    Real.log_le_log (hl w hw) (min_le_left _ _)
  have hv (w : Space 1) (hw : w ∈ positive f) :
      Real.log (cap m c K z w) ≤ Real.log (f w) :=
    Real.log_le_log (hl w hw) (min_le_right _ _)
  simp only [smul_eq_mul]
  change _ ≤ Real.log (min m (f (a • x + b • y)))
  rcases min_choice m (f (a • x+b • y)) with hd|hd
  · rw [hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu x hx) ha)
      (mul_le_mul_of_nonneg_left (hu y hy) hb)).trans_eq
        (by rw [← add_mul,hab,one_mul])
  rw [hd]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hv x hx) ha)
    (mul_le_mul_of_nonneg_left (hv y hy) hb)).trans (hh.2 hx hy ha hb hab)

end Planar.FO
