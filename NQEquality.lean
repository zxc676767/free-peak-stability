import NQCubic
import NCResult

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NQ
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y m : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ} {p q : Space n}
variable {K : ℝ → Set (Space n)}
variable {F G : ℝ → ℝ} {l d k : ℝ}

variable {ι : Type*} {L : Filter ι} {P : ι → Space n → ℝ} {ε : ι → ℝ}

theorem higher_order (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : Tendsto P L (near n s)) (hε : ∀ᶠ j in L, 0<ε j)
    (hb : ∀ᶠ j in L, V.errorV s (P j) ≤ ε j)
    (hl : Tendsto (fun j => slack s u v (P j)/ε j) L (𝓝 0)) :
    Tendsto (fun j => BL.tv (P j) (recon s u v (P j))/ε j) L (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := near_cubic hn hs h
  have hh := (hl.pow 2).const_mul C
  rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [hf.eventually hB,hε,hb,hh.eventually (eventually_lt_nhds
    (pow_pos hr 3))] with j hj hε hb hh
  have ht := FP.tv_nonneg (P j) (recon s u v (P j))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg ht hε.le)]
  apply lt_of_pow_lt_pow_left₀ 3 hr.le
  have hw := hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le)
    (sq_nonneg _))
  rw [div_pow]
  refine (div_le_div_of_nonneg_right hw (by positivity)).trans_lt ?_
  rw [show C * ε j * slack s u v (P j)^2 / ε j^3 =
    C * (slack s u v (P j)/ε j)^2 by field_simp;ring]
  exact hh

/-- Extremality forces a smaller error than the general reconstruction
bound, even measured in total variation at the full deficit scale. -/
theorem extremal {P : ℕ → Space n → ℝ} {ε : ℕ → ℝ}
    (hn : 2≤n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v)
    (hf : ∀ j, Law s (P j)) (hε : ∀ j, 0<ε j) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ j, V.errorV s (P j) ≤ ε j)
    (he : Tendsto (fun j => FP.dist s (P j)/Real.sqrt (ε j))
      atTop (𝓝 (NC.ceiling n s u v))) :
    Tendsto (fun j => BL.tv (P j) (recon s u v (P j))/ε j) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,_⟩ := (NC.equality hn hs h hf hε ht hb).mp he
  exact higher_order (by omega) hs h (near_sequence hn hs hf hε ht hb h₁)
    (Eventually.of_forall hε) (Eventually.of_forall hb) h₂

end Planar.NQ
