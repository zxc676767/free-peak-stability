import JGTVUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

variable {η ε : ℝ}

theorem dist_le_one (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s) :
    FP.dist s f ≤ 1 := by
  obtain ⟨g,hg,_,he,_⟩ := (BL.endpoints hn hs hf.M_eq.1).2
  exact (FP.upper hg he).trans (BL.tv_le hf hg)

theorem allowance_large (hs : 0<1+(n:ℝ)*s) (ha : 0<a) (hab : a<b)
    (hc : 0≤c) (hη : 1≤η) : mass n s 0 ≤ allowance n s a b c η := by
  have hb := ha.trans hab
  have hm := mass_positive hs hb.le
  have hl : 1≤stretch n a b :=
    one_le_pow₀ ((one_le_div (sub_pos.mpr hab)).mpr (by linarith only [ha,hb]))
  have hlo := zero_lt_one.trans_le hl
  apply le_add_of_nonneg_of_le (by positivity)
  have h₁ := mass_mono hs le_rfl hb.le
  have h₂ := mul_le_mul_of_nonneg_right (by linarith only [hl] : 1≤5*stretch n a b) hm.le
  have h₃ := mul_le_mul_of_nonneg_left hη (by positivity : 0≤5*stretch n a b*mass n s b)
  linarith only [h₁,h₂,h₃]

/-- Uniform comparison for arbitrary laws. The two separate errors are the
relative discrepancy of two normalized levels and the L¹ error of a single
scalar amplitude. No separate bound on the input peak or size is required. -/
theorem uniform (hf : Law s f) (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hk : 0<k) (hc : 0≤c) (h₁ : c≤1/4) (h₂ : -s*c ≤ 1/2)
    (hcb : c≤b) (z : Space n) (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s)
    (hab : a<b) (hclose : delta (body s f k c z a) (body s f k c z b) ≤
      η * volume.real (body s f k c z b))
    (hamp : amplitude f s c (M f*k^n*volume.real (body s f k c z b)) ≤ ε) :
    FP.dist s f ≤ ε + (1+ε)/mass n s 0 * allowance n s a b c η := by
  rcases lt_or_ge η 1 with hη|hη
  · exact uniform_small hf hn hs hk hc h₁ h₂ hcb z ha hb hab hclose hamp hη
  have hε := (amplitude_nonneg _ _ _ _).trans hamp
  have h₀ := mass_positive hs (le_refl (0:ℝ))
  have h₃ := allowance_large hs ha.1 hab hc hη
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤(1+ε)/mass n s 0)
  rw [div_mul_cancel₀ _ h₀.ne'] at h₄
  exact (dist_le_one hf hn hs).trans (by linarith only [h₄,hε])

end Planar.JGTV
