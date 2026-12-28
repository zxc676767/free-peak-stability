import LPHead

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

theorem extremes (P : KL.Face A Y) (h : Exposed A Y X) :
    Tendsto (fun n : ℕ => (X n).1) atTop (𝓝 (left A)) ∧
    Tendsto (fun n : ℕ => (X (-(n:ℝ))).1) atTop (𝓝 (right A)) := by
  obtain ⟨C,hC,hc⟩ := P.bounded
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hj := hi.const_mul (2*C)
  rw [mul_zero] at hj
  have ht (p : ℝ) (hp : 0<p) :
      (X p).1≤P.l+2*C*p⁻¹ ∧ P.r-2*C*p⁻¹≤(X (-p)).1 := by
    have hl := left_mem_Icc.mpr P.lr
    have hr := right_mem_Icc.mpr P.lr
    obtain ⟨ha,he,hu⟩ := P.peak h p
    obtain ⟨hb,he',hv⟩ := P.peak h (-p)
    rw [← div_eq_mul_inv]
    constructor
    · rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hp]
      linarith only [hu _ hl,(abs_le.mp (hc _ hl)).1,he,(abs_le.mp (hc _ ha)).2]
    rw [sub_le_comm,le_div_iff₀ hp]
    linarith only [hv _ hr,(abs_le.mp (hc _ hr)).1,he',(abs_le.mp (hc _ hb)).2]
  rw [(range_eq P).1,(range_eq P).2]
  have h₁ := hj.const_add P.l
  have h₂ := hj.const_sub P.r
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (Eventually.of_forall (fun n => (P.support _ (h _).1).1)) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (ht n (by exact_mod_cast hn)).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_
    (Eventually.of_forall (fun n => (P.support _ (h _).1).2))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (ht n (by exact_mod_cast hn)).2

end Planar.LP
