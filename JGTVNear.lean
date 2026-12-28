import JGTVLink

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.JGTV
open Dimension ND Ref BP BL HG HI
variable {n : ℕ} {s c t u v a b r y d k : ℝ} {f g : Space n → ℝ}
variable {z : Space n} {W : Set (Space n)}

/-- On the entire small-deficit filter, only two normalized level bodies
and a common vertex are needed for an upper estimate. -/
theorem near_upper (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : JS.Roots n s u v) :
    ∃ C > 0, ∀ᶠ f in JS.near n s, ∀ z,
      FP.dist s f ≤ C * (V.errorV s f + discrepancy s u v f z) := by
  obtain ⟨A,hA,hB⟩ := JS.near_bound hn hs h
  let a := T s u
  let b := T s v
  let L := stretch n a b
  let B := 4/V.coeff n s
  let J := mass n s 0
  have hp := V.coeff_pos hn hs
  have hB' : 0<B := by unfold B;positivity
  have hb : 0<b := T_pos _ (h.lo.trans h.hi)
  have hab : a<b := T_strict _ h.hi
  have hj : 0<J := mass_positive hs le_rfl
  have hl : 0<L := (stretch_bounds hb hab le_rfl hb.le n).1
  have hm := mass_positive hs hb.le
  refine ⟨A+2/J*(4*(1+L)*B+5*L*mass n s b),by positivity,?_⟩
  have h₁ := JS.offset_limit hn hs h
  have h₂ := h₁.const_mul (-s)
  have h₃ := (JS.error_limit n s).const_mul A
  rw [mul_zero] at h₂ h₃
  filter_upwards [JS.near_data n s, JS.near_cross hn hs h, hB,
    h₁.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
    h₂.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)),
    h₁.eventually (eventually_lt_nhds hb), h₃.eventually (eventually_lt_nhds zero_lt_one)]
    with f hf hx he hc hd ht hu
  intro z
  have ht' := secant_transfer hf.1 hn hs hx.2.2 z hx.1 hc.le hd.le ht.le he.2.1
  let E := V.errorV s f
  let D := discrepancy s u v f z
  let c := JS.offsetF s u v f
  have hD : 0≤D := delta_nn _ _
  have hE : 0<E := hf.2
  have hc' : 0≤c := hx.2.1
  have hu' : A*E < 1 := hu
  have h₄ : c^(n+1) ≤ B*E := he.2.2.2
  have h₅ : (1+A*E)/J ≤ 2/J :=
    div_le_div_of_nonneg_right (by linarith only [hu']) hj.le
  have h₆ : allowance n s a b c D ≤
      (4*(1+L)*B+5*L*mass n s b)*(E+D) := by
    change 4*(1+L)*c^(n+1)+5*L*mass n s b*D ≤ _
    linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0≤4*(1+L)),
      (by positivity : 0 ≤ 4*(1+L)*B*D), (by positivity : 0 ≤ 5*L*mass n s b*E)]
  refine ht'.trans ?_
  have h₇ := mul_le_mul h₅ h₆ (allowance_nn hs hb hab hc' hD) (by positivity)
  change A*E+(1+A*E)/J*allowance n s a b c D ≤ _*(E+D)
  linarith only [h₇,mul_nonneg hA.le hD]

end Planar.JGTV
