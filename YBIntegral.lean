import YJResult

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.YB
open YH YJ Ref
variable {n : ℕ} {s y : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R H : Ω → ℝ}

def traceFn {Ω : Type*} (n : ℕ) (s : ℝ) (R H : Ω → ℝ) (y : ℝ) (ω : Ω) :=
  ((T s y)⁻¹-q n s)*R ω-H ω

theorem trace_int (hR : Integrable R μ) (hH : Integrable H μ) (n : ℕ) (s y : ℝ) :
    Integrable (traceFn n s R H y) μ := (hR.const_mul _).sub hH

omit [MeasurableSpace Ω] in
private theorem weighted (hn : 0<n) (s : ℝ) (R H : Ω → ℝ) (hy : 0<y) (ω : Ω) :
    R ω*XT.signed n s (q n s) y-H ω*XT.w n s y = XT.w n s y*traceFn n s R H y ω := by
  rw [XT.signed,←XT.w_inv hn s hy,traceFn]
  ring

private theorem weight_abs (hn : 0<n) (s : ℝ) (R H : Ω → ℝ) (μ : Measure Ω) (hy : 0<y) :
    (∫ ω, |R ω*XT.signed n s (q n s) y-H ω*XT.w n s y| ∂μ) =
      Real.exp (-y)*(T s y^n*(∫ ω, |traceFn n s R H y ω| ∂μ)) := by
  rw [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [weighted hn s R H hy,abs_mul,abs_of_pos (XT.w_pos n s hy)]
  rfl

private theorem weight_signed (hn : 0<n) (s : ℝ) (R H : Ω → ℝ) (μ : Measure Ω) (hy : 0<y) :
    (∫ ω, R ω*XT.signed n s (q n s) y-H ω*XT.w n s y ∂μ) =
      Real.exp (-y)*(T s y^n*(∫ ω, traceFn n s R H y ω ∂μ)) := by
  rw [←mul_assoc,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (weighted hn s R H hy))

variable [SFinite μ]

theorem height_abs_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    IntegrableOn (fun y => Real.exp (-y)*(T s y^n*(∫ ω, |traceFn n s R H y ω| ∂μ))) (Ioi 0) := by
  have hi := (hR.mul_prod (XT.signed_int hs (q n s))).sub (hH.mul_prod (XT.w_int hs))
  exact hi.abs.integral_prod_right.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => weight_abs hn s R H μ hy)

theorem height_signed_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    IntegrableOn (fun y => Real.exp (-y)*(T s y^n*(∫ ω, traceFn n s R H y ω ∂μ))) (Ioi 0) := by
  have hi := (hR.mul_prod (XT.signed_int hs (q n s))).sub (hH.mul_prod (XT.w_int hs))
  exact hi.integral_prod_right.congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => weight_signed hn s R H μ hy)

theorem mass_abs (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hR : Integrable R μ) (hH : Integrable H μ) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*(T s y^n*(∫ ω, |traceFn n s R H y ω| ∂μ))) =
      loss n s μ R H * FG.J n s 0 := by
  have hi := (hR.mul_prod (XT.signed_int hs (q n s))).sub (hH.mul_prod (XT.w_int hs))
  have hw := integral_integral_swap
    (f:=fun ω y => |R ω*XT.signed n s (q n s) y-H ω*XT.w n s y|) hi.abs
  refine Eq.trans ?_ (hw.symm.trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ hy => (weight_abs hn s R H μ hy).symm)
  rw [loss,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ω
  rw [←fee_integral hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [weighted hn s R H hy,abs_mul,abs_of_pos (XT.w_pos n s hy),traceFn]

theorem mass_signed (hn : 0<n) (hs : 0<1+(n:ℝ)*s)
    (hR : Integrable R μ) (hH : Integrable H μ) (hm : (∫ ω, H ω ∂μ)=0) :
    (∫ y in Ioi (0:ℝ), Real.exp (-y)*(T s y^n*(∫ ω, traceFn n s R H y ω ∂μ))) = 0 := by
  have hi := (hR.mul_prod (XT.signed_int hs (q n s))).sub (hH.mul_prod (XT.w_int hs))
  have hw := integral_integral_swap
    (f:=fun ω y => R ω*XT.signed n s (q n s) y-H ω*XT.w n s y) hi
  refine Eq.trans ?_ (hw.symm.trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ hy => (weight_signed hn s R H μ hy).symm)
  have h₀ : (∫ y in Ioi 0, XT.signed n s (q n s) y)=0 := by
    have h₁ := mean_integral hn hs
    rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn (fun y => XT.w n s y*(T s y)⁻¹)
      (XT.w (n-1) s) (Ioi 0) from fun _ hy => XT.w_inv hn s hy)] at h₁
    unfold XT.signed
    rw [integral_sub (XT.w_int (smaller hs (Nat.sub_le n 1)))
      ((XT.w_int hs).const_mul (q n s)),integral_const_mul,XT.mass n,h₁,sub_self]
  have hx (ω : Ω) : (∫ y in Ioi 0, R ω*XT.signed n s (q n s) y-H ω*XT.w n s y) =
      -(H ω * FG.J n s 0) := by
    rw [integral_sub ((XT.signed_int hs (q n s)).const_mul (R ω)) ((XT.w_int hs).const_mul (H ω)),
      integral_const_mul,integral_const_mul,XT.mass,h₀,mul_zero,zero_sub]
  simp_rw [hx]
  rw [integral_neg,integral_mul_const,hm,zero_mul,neg_zero]

end Planar.YB
