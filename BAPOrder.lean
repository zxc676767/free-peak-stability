import BAPLine
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open YR OW
variable {n : ℕ} {K : Set (Space n)} {S H J Y : ℕ → Set (Space n)}
  {d a : ℕ → ℝ} {α : ℝ} {F G : Dir n → ℝ} {U V : ℕ → Dir n → ℝ}

theorem ordered (g : Strong U G) (hv : ∀ᶠ j in atTop, Integrable (V j) (σ n))
    (h₀ : (∫ ω, G ω ∂σ n) = 0)
    (hm : Tendsto (fun j => ∫ ω, V j ω ∂σ n) atTop (𝓝 0))
    (hle : ∀ᶠ j in atTop, (∀ ω, U j ω≤V j ω) ∨ (∀ ω, V j ω≤U j ω)) :
    Strong V G := by
  have hh := g.integral
  rw [h₀] at hh
  have ht := ((hm.sub hh).abs).add g.error
  rw [sub_zero,abs_zero,zero_add] at ht
  refine ⟨hv,g.lim,squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => abs_nonneg _) ?_ ht⟩
  filter_upwards [hv,g.seq,hle] with j hi hj h
  have hx : (∫ ω, |V j ω-U j ω| ∂σ n) =
      |(∫ ω, V j ω ∂σ n)-(∫ ω, U j ω ∂σ n)| := by
    rcases h with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono hj hi h)),←integral_sub hi hj]
      exact integral_congr_ae (Eventually.of_forall fun ω => abs_of_nonneg (sub_nonneg.mpr (h ω)))
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (integral_mono hi hj h)),←integral_sub hj hi]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr (h ω))))
  have h₁ : Integrable (fun ω => |V j ω-U j ω|) (σ n) := (hi.sub hj).abs
  have h₂ : Integrable (fun ω => |U j ω-G ω|) (σ n) := (hj.sub g.lim).abs
  rw [←hx,←integral_add h₁ h₂]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (h₁.add h₂)
    (Eventually.of_forall fun ω => abs_sub_le _ _ _)

theorem read [Nontrivial (Space n)] (hn : 1<n) (h : Aligned K S H J d F)
    (ha : Tendsto a atTop (𝓝 α))
    (hy : ∀ᶠ j in atTop, PR.Solid (Y j) ∧ 0∈interior (Y j))
    (hm : ∃ D>0, ∀ᶠ j in atTop, |volume.real (Y j)-1| ≤ D*(d j)^2)
    (hle : ∀ᶠ j in atTop,
      (∀ ω, rayLine (S j) (H j) (a j) ω^n ≤ power (Y j) ω) ∨
      (∀ ω, power (Y j) ω ≤ rayLine (S j) (H j) (a j) ω^n)) :
    Strong (fun j ω => (power (Y j) ω-power (S j) ω)/d j)
      (fun ω => (n:ℝ)*power K ω*(2*α*F ω)) := by
  have hn' : 0<n := by omega
  refine ordered (line_power h ha n) ?_ ?_ ?_ ?_
  · filter_upwards [hy,h.pair] with j hj hp
    exact ((power_mass hn' hj.1 hj.2).1.sub (power_mass hn' hp.a hp.a0).1).div_const _
  · have he : (fun ω => (n:ℝ)*power K ω*(2*α*F ω)) =
        fun ω => ((n:ℝ)*(2*α))*(power K ω*F ω) := by
      funext ω;ring
    rw [he,integral_const_mul,ICY.aligned_zero hn h,mul_zero]
  · obtain ⟨D,_,hD⟩ := hm
    have ht := h.scale.const_mul (D*(n:ℝ))
    rw [mul_zero] at ht
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hy,h.pair,hD] with j hj hp hd
    obtain ⟨h₁,h₂⟩ := power_mass hn' hj.1 hj.2
    obtain ⟨h₃,h₄⟩ := power_mass hn' hp.a hp.a0
    rw [Real.dist_eq,sub_zero,integral_div,integral_sub h₁ h₃,h₂,h₄,h.unitA,
      ←sub_mul,abs_div,abs_mul,abs_of_pos (h.pos j),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),
      div_le_iff₀ (h.pos j)]
    exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)).trans_eq (by ring)
  filter_upwards [hle] with j hj
  exact hj.imp
    (fun ht ω => div_le_div_of_nonneg_right (sub_le_sub (ht ω) le_rfl) (h.pos j).le)
    (fun ht ω => div_le_div_of_nonneg_right (sub_le_sub (ht ω) le_rfl) (h.pos j).le)

end Planar.BAP
