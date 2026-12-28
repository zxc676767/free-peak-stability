import QLNoiseBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QL
variable {k : ℕ} {D e x y t a b : ℝ}

def band (D : ℝ) := Ioc (Real.exp (-1/D)) 1
def curve (k : ℕ) (D x : ℝ) :=
  Real.log (2*D)+Real.log (weight D x)-((k:ℝ)+1)*Real.log x
def slopeC (k : ℕ) (D x : ℝ) := (D/weight D x-((k:ℝ)+1))/x
def accC (k : ℕ) (D x : ℝ) :=
  ((k:ℝ)+1-D/weight D x-(D/weight D x)^2)/x^2

theorem mem_band (hD : 0 < D) : x ∈ band D ↔ x ∈ Ioc 0 1 ∧ 0 < weight D x := by
  have h (hx : 0 < x) : Real.exp (-1/D) < x ↔ 0 < weight D x := by
    rw [← Real.lt_log_iff_exp_lt hx,div_lt_iff₀ hD,weight,mul_comm]
    constructor <;> intro h1 <;> linarith
  exact ⟨fun hx => let p := lt_trans (Real.exp_pos _) hx.1
                   ⟨⟨p,hx.2⟩,(h p).mp hx.1⟩,
    fun hx => ⟨(h hx.1.1).mpr hx.2,hx.1.2⟩⟩

theorem weight_deriv (D : ℝ) (hx : 0 < x) :
    HasDerivAt (weight D) (D*x⁻¹) x :=
  ((Real.hasDerivAt_log hx.ne').const_mul D).const_add _

theorem curve_deriv (k : ℕ) (hD : 0 < D) (hx : x ∈ band D) :
    HasDerivAt (curve k D) (slopeC k D x) x := by
  obtain ⟨⟨hp,_⟩,hw⟩ := (mem_band hD).mp hx
  have h := (((weight_deriv D hp).log hw.ne').const_add (Real.log (2*D))).sub
    ((Real.hasDerivAt_log hp.ne').const_mul ((k:ℝ)+1))
  convert h using 1
  unfold slopeC
  field_simp
  ring

theorem slope_deriv (k : ℕ) (hD : 0 < D) (hx : x ∈ band D) :
    HasDerivAt (slopeC k D) (accC k D x) x := by
  obtain ⟨⟨hp,_⟩,hw⟩ := (mem_band hD).mp hx
  have h := ((((hasDerivAt_const x D).div (weight_deriv D hp) hw.ne').sub_const
    ((k:ℝ)+1))).div (hasDerivAt_id' x) hp.ne'
  convert h using 1
  unfold accC
  field_simp
  ring

theorem curve_shape (hD : 0 < D) (hk : (k:ℝ)+1 ≤ D^2) :
    ConcaveOn ℝ (band D) (curve k D) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f':=slopeC k D) (f'':=accC k D)
    (convex_Ioc _ _) (fun x hx => (curve_deriv k hD hx).continuousAt.continuousWithinAt)
    (fun x hx => (curve_deriv k hD (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (slope_deriv k hD (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  obtain ⟨⟨hp,hm⟩,hw⟩ := (mem_band hD).mp (interior_subset hx)
  have hw1 : weight D x ≤ 1 :=
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hD.le (Real.log_nonpos hp.le hm))
  have hq : D ≤ D / weight D x :=
    (le_div_iff₀ hw).mpr (mul_le_of_le_one_right hD.le hw1)
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_le_pow_left₀ hD.le hq 2])
    (sq_nonneg _)

end Planar.QL
