import LogConcavity

/-! Convex order against finite tests implies the exponential bound
without assuming exponential integrability of the dominated variable. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Planar.Center

def tangent (u t : ℝ) := Real.exp u * (1+t-u)
def cap (k t : ℝ) := tangent (min t k) t

theorem tangent_le (u t : ℝ) : tangent u t ≤ Real.exp t := by
  have h := Real.add_one_le_exp (t-u)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos u)] at h
  unfold tangent
  linarith only [h]

theorem cap_eq {t k : ℝ} (h : t ≤ k) : cap k t = Real.exp t := by
  simp [cap,tangent,min_eq_left h]

theorem cap_nn (k t : ℝ) : 0 ≤ cap k t :=
  mul_nonneg (Real.exp_pos _).le (by linarith [min_le_left t k])

theorem cap_upper {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    cap k t ≤ Real.exp k * (1+|t|) := by
  rcases le_total t k with h|h
  · rw [cap_eq h]
    exact (Real.exp_le_exp.mpr h).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (by linarith [abs_nonneg t]))
  · rw [cap,min_eq_right h,tangent]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) (Real.exp_pos k).le

theorem support {u k : ℝ} (hu : u ≤ k) (t : ℝ) : tangent u t ≤ cap k t := by
  rcases le_total t k with h|h
  · rw [cap_eq h]; exact tangent_le u t
  · rw [cap,min_eq_right h]
    have ha := tangent_le u k
    unfold tangent at ha ⊢
    linarith only [ha,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (sub_nonneg.mpr h)]

theorem cap_convex (α k : ℝ) : ConvexOn ℝ univ (fun t => cap k (α*t)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let u := min (α*(a*x+b*y)) k
  have hu : u ≤ k := min_le_right _ _
  calc
    _ = a*tangent u (α*x) + b*tangent u (α*y) := by
      change tangent u _ = _
      unfold tangent
      linear_combination -(Real.exp u)*(1-u)*hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (support hu _) ha)
       (mul_le_mul_of_nonneg_left (support hu _) hb)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}

def ConvexOrder (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure Ω') (Y : Ω' → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable (φ ∘ X) μ → Integrable (φ ∘ Y) ν →
    (∫ x, φ (X x) ∂μ) ≤ (∫ y, φ (Y y) ∂ν)

theorem cap_integrable [IsFiniteMeasure μ] (hi : Integrable X μ) (α : ℝ) (n : ℕ) :
    Integrable (fun x => cap n (α*X x)) μ := by
  have hc : Continuous (fun t : ℝ => cap n (α*t)) := by unfold cap tangent; fun_prop
  apply (((integrable_const (1:ℝ)).add (hi.const_mul α).abs).const_mul
    (Real.exp n)).mono' (hc.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg (cap_nn _ _)]
  exact cap_upper (by positivity) _

theorem exp_of_convex_order [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hx : Integrable X μ) (hy : Integrable Y ν) (ho : ConvexOrder μ X ν Y)
    {α : ℝ} (he : Integrable (fun y => Real.exp (α*Y y)) ν) :
    Integrable (fun x => Real.exp (α*X x)) μ ∧
      (∫ x, Real.exp (α*X x) ∂μ) ≤ ∫ y, Real.exp (α*Y y) ∂ν := by
  let g := fun (n : ℕ) (x : Ω) => ENNReal.ofReal (cap n (α*X x))
  have hmono (x : Ω) : Monotone (fun n => g n x) := by
    intro m n h
    apply ENNReal.ofReal_le_ofReal
    exact support ((min_le_right _ (m:ℝ)).trans (Nat.cast_le.mpr h)) _
  have hsup (x : Ω) : ENNReal.ofReal (Real.exp (α*X x)) = ⨆ n, g n x := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (tangent_le _ _))
    obtain ⟨n,hn⟩ := exists_nat_gt (α*X x)
    exact le_iSup_of_le n (by simp [g,cap_eq hn.le])
  have hb : (∫⁻ x, ENNReal.ofReal (Real.exp (α*X x)) ∂μ) ≤
      ENNReal.ofReal (∫ y, Real.exp (α*Y y) ∂ν) := by
    simp_rw [hsup]
    rw [lintegral_iSup' (f:=g)
      (fun n => (cap_integrable hx α n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall hmono)]
    refine iSup_le fun n => ?_
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (cap_integrable hx α n)
      (Eventually.of_forall fun _ => cap_nn _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact (ho _ (cap_convex α n) (cap_integrable hx α n) (cap_integrable hy α n)).trans
      (integral_mono (cap_integrable hy α n) he (fun _ => tangent_le _ _))
  have hn : 0 ≤ᵐ[μ] (fun x => Real.exp (α*X x)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hi : Integrable (fun x => Real.exp (α*X x)) μ :=
    ⟨(show Continuous (fun t : ℝ => Real.exp (α*t)) by fun_prop).comp_aestronglyMeasurable
      hx.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
        (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ => (Real.exp_pos _).le)).mp hb⟩

end Planar.Center
