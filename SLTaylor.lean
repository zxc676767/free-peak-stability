import SLDerivative

/-! Positive-part representation by Stieltjes integration. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.SL

variable {φ : ℝ → ℝ} {a b : ℝ}

theorem simplex (G : StieltjesFunction) (a b : ℝ) :
    (∫ u in Ioc a b, b-u ∂G.measure) = ∫ t in Ioc a b, G t - G a := by
  let f (u t : ℝ) := if u ≤ t then (1:ℝ) else 0
  letI : IsFiniteMeasure (G.measure.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ,G.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (Function.uncurry f)
      ((G.measure.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    exact (integrable_const (1:ℝ)).indicator (measurableSet_le measurable_fst measurable_snd)
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have e : f u = (Ici u).indicator (fun _ => (1:ℝ)) := by
      ext t; simp [f,indicator]
    have he : Ioc a b ∩ Ici u = Icc u b := by
      ext z
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hu.1.trans_le h.1,h.2⟩,h.1⟩⟩
    dsimp only
    rw [e,setIntegral_indicator measurableSet_Ici,he,setIntegral_const,
      smul_eq_mul,mul_one,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu.2)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have e : (fun u => f u t) = (Iic t).indicator (fun _ => (1:ℝ)) := by
      ext u; simp [f,indicator]
    dsimp only
    rw [e,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr ht.2,
      setIntegral_const,smul_eq_mul,mul_one,measureReal_def,G.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (G.mono ht.1.le))]


theorem taylor_plus (h : ConvexOn ℝ univ φ) (hab : a ≤ b) :
    (∫ u in Ioc a b, b-u ∂(gradient h).measure) = φ b - φ a - (b-a) * gradient h a := by
  rw [simplex,integral_sub (gradient h).mono.intervalIntegrable.1 (integrable_const _),
    gradient_integral h hab,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab)]

theorem taylor_minus (h : ConvexOn ℝ univ φ) (hab : a ≤ b) :
    (∫ u in Ioc a b, u-a ∂(gradient h).measure) = φ a - φ b + (b-a) * gradient h b := by
  have h₁ : IntegrableOn (fun u => b-u) (Ioc a b) (gradient h).measure :=
    (continuous_const.sub continuous_id).integrableOn_Ioc
  have h₂ : IntegrableOn (fun u => u-a) (Ioc a b) (gradient h).measure :=
    (continuous_id.sub continuous_const).integrableOn_Ioc
  have e : (fun u => (b-u)+(u-a)) = (fun _ : ℝ => b-a) := by ext; ring
  have h₃ := integral_add h₁ h₂
  rw [e,taylor_plus h hab,setIntegral_const,smul_eq_mul,measureReal_def,
    StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ((gradient h).mono hab))]
    at h₃
  linarith only [h₃]


def kernel (x u : ℝ) := if 0 < u then max (x-u) 0 else max (u-x) 0

theorem kernel_nn (x u : ℝ) : 0 ≤ kernel x u := by unfold kernel; split <;> exact le_max_right _ _

theorem kernel_pos {x u : ℝ} (hu : u ∈ Ioc 0 x) : kernel x u = x-u := by
  rw [kernel,if_pos hu.1,max_eq_left (sub_nonneg.mpr hu.2)]

theorem kernel_neg {x u : ℝ} (hu : u ∈ Ioc x 0) : kernel x u = u-x := by
  rw [kernel,if_neg (not_lt.mpr hu.2),max_eq_left (sub_nonneg.mpr hu.1.le)]

theorem kernel_pos_repr {x : ℝ} (hx : 0 ≤ x) :
    kernel x = (Ioc 0 x).indicator (fun u => x-u) := by
  ext u
  by_cases hu : u ∈ Ioc 0 x
  · rw [indicator_of_mem hu, kernel_pos hu]
  rw [indicator_of_not_mem hu,kernel]
  split
  · rename_i h
    exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun e => hu ⟨h,e⟩))
  · rename_i h
    exact max_eq_right (sub_nonpos.mpr ((le_of_not_gt h).trans hx))

theorem kernel_neg_repr {x : ℝ} (hx : x ≤ 0) :
    kernel x = (Ioc x 0).indicator (fun u => u-x) := by
  ext u
  by_cases hu : u ∈ Ioc x 0
  · rw [indicator_of_mem hu, kernel_neg hu]
  rw [indicator_of_not_mem hu,kernel]
  split
  · rename_i h
    exact max_eq_right (sub_nonpos.mpr (hx.trans h.le))
  · rename_i h
    exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun e => hu ⟨e,le_of_not_gt h⟩))

theorem kernel_integrable (G : StieltjesFunction) (x : ℝ) :
    Integrable (kernel x) G.measure := by
  rcases le_total 0 x with h|h
  · rw [kernel_pos_repr h,integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.sub continuous_id).integrableOn_Ioc
  · rw [kernel_neg_repr h,integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_id.sub continuous_const).integrableOn_Ioc

theorem kernel_integral (h : ConvexOn ℝ univ φ) (x : ℝ) :
    (∫ u, kernel x u ∂(gradient h).measure) = φ x - φ 0 - x * gradient h 0 := by
  rcases le_total 0 x with h₁|h₁
  · rw [kernel_pos_repr h₁,integral_indicator measurableSet_Ioc,taylor_plus h h₁,sub_zero]
  · rw [kernel_neg_repr h₁,integral_indicator measurableSet_Ioc,taylor_minus h h₁]
    ring

end Planar.SL

