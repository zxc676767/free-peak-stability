import HCRoot

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HC

variable {d : ℕ} {a b m q z r t x y T H : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R α B G : Ω → ℝ}

def volume (μ : Measure Ω) (B α : Ω → ℝ) (t : ℝ) :=
  ∫ y, (1+t*α y)*B y ∂μ

/-- The normalized support of B is integrated against the cone probability
of A. The last hypothesis is a trace inequality tested against α. -/
theorem cone_bound (hα : Integrable α μ) (hB : Integrable B μ)
    (hp : ∀ᵐ y ∂μ, 0 ≤ B y) (ht : ∀ᵐ y ∂μ, |α y| ≤ T)
    (hs : |t| * T ≤ 1/2) (hm : (∫ y, B y ∂μ) = m)
    (hb : 1/2 ≤ volume μ B α t) (hb' : volume μ B α t ≤ 1)
    (hmix : volume μ B α t ≤ m^2) (hz : volume μ B α t ^ 2 ≤ z)
    (hr : (∫ y, α y * B y ∂μ)^2 ≤ T^2*(m^2-z)) :
    |m-1| ≤ 6*T^2*t^2 ∧ m^2-z ≤ 9*T^2*t^2 := by
  have hi : Integrable (fun y => α y * B y) μ :=
    hB.bdd_mul' hα.1 (by simpa only [Real.norm_eq_abs] using ht)
  have ht' : Integrable (fun y => (1+t*α y)*B y) μ := by
    simp only [add_mul,one_mul,mul_assoc]
    exact hB.add (hi.const_mul _)
  have hv : volume μ B α t = m + t*(∫ y, α y * B y ∂μ) := by
    simp only [volume,add_mul,one_mul,mul_assoc]
    rw [integral_add hB (hi.const_mul _),integral_const_mul,hm]
  have hn : 0 ≤ m := hm ▸ integral_nonneg_of_ae hp
  have hu : m ≤ 2 := by
    have hh : (∫ y, (1/2:ℝ)*B y ∂μ) ≤ volume μ B α t := by
      apply integral_mono_ae (hB.const_mul _) ht'
      filter_upwards [hp,ht] with y hy hh
      have h : |t*α y| ≤ 1/2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans hs
      exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp h).1]) hy
    rw [integral_const_mul,hm] at hh
    linarith
  have hv' : (m-volume μ B α t)^2 ≤ T^2*t^2*(m^2-z) := by
    rw [hv]
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg t)]
  exact (second_bound hb hb' hn hu hmix hz rfl hv').2.2

end Planar.HC

