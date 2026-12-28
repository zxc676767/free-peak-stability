import KLGrid

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

theorem segment_bound (P : Face A Y) {C : ℝ} (hC : ∀ x∈Icc P.l P.r, |P.F x|≤C)
    (ha : a∈Icc P.l P.r) (hb : b∈Icc P.l P.r) (hab : a≤b) :
    |∫ x in a..b, P.F x| ≤ C*(b-a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=P.F) (C:=C) (a:=a) (b:=b) (fun x hx =>
      hC x ((uIcc_subset_Icc ha hb) (uIoc_subset_uIcc hx)))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem tails (P : Face A Y) (h : Exposed A Y X) {C : ℝ} (hC : 0<C)
    (hc : ∀ x∈Icc P.l P.r, |P.F x|≤C) (hp : 0<p) :
    |P.area - ∫ x in (X p).1..(X (-p)).1, P.F x| ≤ p⁻¹*(4*C^2) := by
  have hl := left_mem_Icc.mpr P.lr
  have hr := right_mem_Icc.mpr P.lr
  obtain ⟨ha,he,hu⟩ := P.peak h p
  obtain ⟨hb,he',hv⟩ := P.peak h (-p)
  have he₁ : (X p).1-P.l ≤ 2*C/p := by
    rw [le_div_iff₀ hp]
    linarith only [hu _ hl,(abs_le.mp (hc _ hl)).1,he,(abs_le.mp (hc _ ha)).2]
  have he₂ : P.r-(X (-p)).1 ≤ 2*C/p := by
    rw [le_div_iff₀ hp]
    linarith only [hv _ hr,(abs_le.mp (hc _ hr)).1,he',(abs_le.mp (hc _ hb)).2]
  have h₁ := (segment_bound P hc hl ha ha.1).trans (mul_le_mul_of_nonneg_left he₁ hC.le)
  have h₂ := (segment_bound P hc hb hr hb.2).trans (mul_le_mul_of_nonneg_left he₂ hC.le)
  rw [Face.area,← intervalIntegral.integral_add_adjacent_intervals (P.int hl hb) (P.int hb hr),
    ← intervalIntegral.integral_add_adjacent_intervals (P.int hl ha) (P.int ha hb)]
  rw [div_eq_mul_inv] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-- Convergence of tangent sums. Flat edges and arbitrary selections from
the exposed face are allowed. -/
theorem area_limit (P : Face A Y) (h : Exposed A Y X) :
    Tendsto (approxArea Y X) atTop (𝓝 P.area) := by
  obtain ⟨C,hC,hc⟩ := P.bounded
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hb := hi.mul_const ((P.r-P.l)^2+4*C^2)
  rw [zero_mul] at hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,hb.eventually (eventually_lt_nhds hε)]
    with n hn hlt
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := area_middle P h n hn
  have h₃ := abs_le.mp (tails P h hC hc hp)
  rw [Real.dist_eq,abs_lt]
  have hn' : 0 ≤ (n:ℝ)⁻¹*(P.r-P.l)^2 := by positivity
  constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,hlt,hn']

end Planar.KL
