import LDVolume
import TZSlope

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

theorem primitive_deriv (n : ℕ) (hn : 0<n) (x : ℝ) :
    HasDerivAt (primitive n) (x^(n-1)) x := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  simpa only [primitive,mul_div_cancel_left₀ _ hp] using
    ((hasDerivAt_pow n x).div_const (n:ℝ))

theorem secant (n : ℕ) (hn : 0<n) (u v : ℝ) :
    ∃ w ∈ Icc (min u v) (max u v),
      primitive n u - primitive n v = w^(n-1)*(u-v) := by
  rcases le_total v u with h|h
  · rw [min_eq_right h,max_eq_left h]
    exact TZ.mvt h (fun t _ => primitive_deriv n hn t)
  rw [min_eq_left h,max_eq_right h]
  obtain ⟨w,hw,he⟩ := TZ.mvt h (f:=primitive n) (g:=fun t => t^(n-1))
    (fun t _ => primitive_deriv n hn t)
  exact ⟨w,hw,by linarith only [he]⟩

/-- False uses the radius variation. True uses support functions
    of the polar bodies, with the reciprocal derivative absorbed. -/
def linearTerm (n : ℕ) (dual : Bool) (r u v : ℝ) :=
  if dual then r^(n+1)*(v⁻¹-u⁻¹) else r^(n-1)*(u-v)

def factor (n : ℕ) (dual : Bool) (z : ℝ × ℝ × ℝ) :=
  z.1^(n-1) * (if dual then z.2.1*z.2.2 else 1)

theorem factor_eq (n : ℕ) (hn : 0<n) (dual : Bool) {r u v : ℝ}
    (hr : 0<r) (hu : 0<u) (hv : 0<v) (w : ℝ) :
    factor n dual (w/r,u/r,v/r) * linearTerm n dual r u v = w^(n-1)*(u-v) := by
  have he : r^(n+1) = r^(n-1)*r^2 := by
    rw [← pow_add,show n-1+2=n+1 by omega]
  cases dual <;> simp only [linearTerm,factor,div_pow,he,if_true,Bool.false_eq_true,if_false]
    <;> field_simp <;> ring

theorem scalar_modulus (n : ℕ) (hn : 0<n) (dual : Bool) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0, ∀ r u v : ℝ, 0<r → 0<u → 0<v →
      |u-r| ≤ η*r → |v-r| ≤ η*r →
      |primitive n u - primitive n v - linearTerm n dual r u v| ≤
        ε*|linearTerm n dual r u v| := by
  have hc : Continuous (factor n dual) := by
    unfold factor
    cases dual <;> simp only [if_true,Bool.false_eq_true,if_false] <;> fun_prop
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=(1,1,1))) ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro r u v hr hu hv h₁ h₂
  obtain ⟨w,hw,ht⟩ := secant n hn u v
  have hw' : |w-r| ≤ δ/2*r := by
    rw [abs_le] at *
    constructor
    · have h : r+ -(δ/2*r) ≤ min u v :=
        le_min (by linarith only [h₁]) (by linarith only [h₂])
      linarith only [h,hw.1]
    have h : max u v ≤ r+δ/2*r :=
      max_le (by linarith only [h₁]) (by linarith only [h₂])
    linarith only [h,hw.2]
  have hdist (x : ℝ) (hx : |x-r| ≤ δ/2*r) : dist (x/r) 1 < δ := by
    rw [Real.dist_eq,div_sub_one hr.ne',abs_div,abs_of_pos hr]
    exact ((div_le_iff₀ hr).mpr hx).trans_lt (half_lt_self hδ)
  have h := he (x:=(w/r,u/r,v/r)) (by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt (hdist _ hw') (max_lt (hdist _ h₁) (hdist _ h₂)))
  rw [Real.dist_eq,show factor n dual (1,1,1) = 1 by simp [factor]] at h
  rw [ht,← factor_eq n hn dual hr hu hv,← sub_one_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)

end Planar.LD

