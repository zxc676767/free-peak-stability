import JHFinite
import JGRaw

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.JH
open QP
variable {n : ℕ} {a b t : ℝ}


def cap (n : ℕ) (t : ℝ) := {z : Vec n | 0 ≤ z ∧ S n z ≤ cut n t}

def pdf (n : ℕ) (t : ℝ) (z : Vec n) :=
  if z ∈ cap n t then Real.exp (-S n z)/F n (cut n t) else 0

theorem cap_meas (n : ℕ) (t : ℝ) : MeasurableSet (cap n t) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le (S_meas n) measurable_const)

theorem pdf_meas (n : ℕ) (t : ℝ) : Measurable (pdf n t) :=
  Measurable.ite (cap_meas n t) ((S_meas _).neg.exp.div_const _) measurable_const

theorem pdf_nn (n : ℕ) (t : ℝ) (z : Vec n) : 0 ≤ pdf n t z := by
  rw [pdf]
  split
  · exact div_nonneg (Real.exp_pos _).le measureReal_nonneg
  exact le_rfl

theorem below_mass (hn : 0 < n) (ha : 0 < cut n t) : 0 < F n (cut n t) := by
  rw [F_eq hn ha]
  exact div_pos (HD.G_pos _ ha) (by positivity)

theorem below_cap (n : ℕ) (t : ℝ) : ∀ᵐ z ∂below n t, z ∈ cap n t := by
  apply Measure.ae_smul_measure
  exact (JG.raw_nn n).filter_mono ae_restrict_le |>.and
    (ae_restrict_mem (measurableSet_le (S_meas n) measurable_const))

theorem below_density (hn : 0 < n) (ha : 0 < cut n t) :
    below n t = volume.withDensity (fun z => ENNReal.ofReal (pdf n t z)) := by
  let A := {z | S n z ≤ cut n t}
  have hm : MeasurableSet A := measurableSet_le (S_meas n) measurable_const
  have he : below n t = (ENNReal.ofReal (F n (cut n t)))⁻¹ • (raw n).restrict A := by
    rw [F,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [he,JG.raw_density,restrict_withDensity hm,← withDensity_indicator hm,
    ← withDensity_smul _ ((JG.ex_meas n).ennreal_ofReal.indicator hm)]
  congr 1
  ext z
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hz : 0 ≤ z <;> by_cases hz' : S n z ≤ cut n t <;>
    simp [pdf,cap,A,JG.ex,hz,hz',ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_inv_of_pos (below_mass hn ha),
      div_eq_mul_inv,mul_comm]

theorem S_lin (x y : Vec n) (a b : ℝ) :
    S n (a • x + b • y) = a*S n x + b*S n y := by
  simp [S,Finset.sum_add_distrib,Finset.mul_sum]

theorem cap_convex (n : ℕ) (t : ℝ) : Convex ℝ (cap n t) := by
  intro x hx y hy a b ha hb he
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),?_⟩
  rw [S_lin]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

theorem pdf_support (hn : 0 < n) (ha : 0 < cut n t) :
    {x | 0 < pdf n t x} = cap n t := by
  ext x
  by_cases hx : x ∈ cap n t
  · exact iff_of_true (by rw [mem_setOf,pdf,if_pos hx];exact div_pos (Real.exp_pos _) (below_mass hn ha)) hx
  simp [pdf,hx]

theorem pdf_log (hn : 0 < n) (ha : 0 < cut n t) {x : Vec n} (hx : x ∈ cap n t) :
    Real.log (pdf n t x) = -S n x - Real.log (F n (cut n t)) := by
  rw [pdf,if_pos hx,Real.log_div (by positivity) (below_mass hn ha).ne',Real.log_exp]

theorem pdf_concave (hn : 0 < n) (ha : 0 < cut n t) :
    ConcaveOn ℝ {x | 0 < pdf n t x} (fun x => Real.log (pdf n t x)) := by
  rw [pdf_support hn ha]
  refine ⟨cap_convex _ _,?_⟩
  intro x hx y hy a b hp hq he
  dsimp only
  rw [pdf_log hn ha hx,pdf_log hn ha hy,pdf_log hn ha (cap_convex n t hx hy hp hq he),
    S_lin,smul_eq_mul,smul_eq_mul]
  exact le_of_eq (by linear_combination -Real.log (F n (cut n t))*he)

end Planar.JH
