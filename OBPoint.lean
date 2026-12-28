import OBLog
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.LB
open Dimension ND Ref BP BL PR
variable {s x t : ℝ}

namespace Median
theorem sign : MonotoneOn F (Ioi 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f':=G) (convex_Ioi _)
    (fun _ hx => (df hx).continuousAt.continuousWithinAt)
    (fun _ hx => (df (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => gpos (interior_subset hx))

theorem cutoff (hs : 0<1+2*s) : ∃ t, 0<t ∧ Z s t = 1 ∧
    Real.exp (-s*t)=1/(1+2*s) ∧
    1/2 ≤ Real.exp (-t)*P (1+2*s)/(1+2*s)^2 := by
  by_cases h : s=0
  · subst s
    refine ⟨2,by norm_num,by norm_num [Z,T],by norm_num,?_⟩
    have hh := gpos zero_lt_one
    norm_num [G,P] at hh
    have he : Real.exp 2 ≤ 10 := (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith)
    norm_num [P, Real.exp_neg]
    have hi := one_div_le_one_div_of_le (Real.exp_pos 2) he
    rw [one_div,one_div] at hi
    linarith
  let a := 1+2*s
  have ha : 0<a := hs
  have hp : 0<P a := by unfold P; positivity
  let u := Real.log a/s
  have hu : s*u = Real.log a := mul_div_cancel₀ _ h
  have he : Real.exp (-s*u)=1/a := by
    rw [neg_mul,hu,Real.exp_neg,Real.exp_log ha,one_div]
  have hz : Z s u = 1 := by
    rw [Z,T,if_neg h,he]
    unfold a
    field_simp
    ring
  refine ⟨u,?_,hz,he,?_⟩
  · by_contra! h'
    have hm := (T_strict s).monotone h'
    have hz' : T s 0=0 := by simp [T]
    rw [hz'] at hm
    rw [Z] at hz
    linarith only [hz,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(1+2*s)/2) hm]
  have hf : F a=(a-1)*(Real.log (2*P a)-2*Real.log a-u) := by
    unfold F
    have h' : (a-1)*u = 2*Real.log a := by
      change (1+2*s-1)*u = _
      linarith
    linarith
  have h₀ : F 1=0 := by simp [F]
  have hf' : 0 ≤ Real.log (2*P a)-2*Real.log a-u := by
    rcases lt_trichotomy a 1 with hl|hl|hl
    · exact nonneg_of_mul_nonpos_right (by rw [← hf,← h₀];exact sign ha (mem_Ioi.mpr zero_lt_one) hl.le)
        (sub_neg.mpr hl)
    · unfold a at hl; exact (h (by linarith)).elim
    exact nonneg_of_mul_nonneg_right (by rw [← hf,← h₀];exact sign (mem_Ioi.mpr zero_lt_one) ha hl.le)
      (sub_pos.mpr hl)
  have hb : a^2 ≤ Real.exp (-u)*(2*P a) := by
    have hl := Real.exp_le_exp.mpr
      (show Real.log a + Real.log a ≤ -u+Real.log (2*P a) by linarith only [hf'])
    rwa [Real.exp_add,Real.exp_add,Real.exp_log ha,Real.exp_log (by positivity),← sq] at hl
  change 1/2 ≤ Real.exp (-u)*P a/a^2
  exact (le_div_iff₀ (by positivity : 0<a^2)).mpr (by linear_combination hb / 2)
end Median

end Planar.LB
