import JIInvariant
import JAGamma

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

open Center

theorem centered_shannon (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (fun x => -Real.log (f x) - shannon f) =ᵐ[sampling f]
      (fun x => information f x - mean f) := by
  rw [EventuallyEq,sampling,ae_withDensity_iff hf.usc.measurable.ennreal_ofReal]
  filter_upwards with x hx
  have hp : 0 < f x := by
    by_contra! h
    exact hx (ENNReal.ofReal_eq_zero.mpr h)
  rw [information,Real.log_div hf.M_eq.1.ne' hp.ne',← (shannon_var hf hn hs).1]
  ring

/-- Introductory comparison directly in terms of the unshifted density,
differential entropy, and a Gamma law with shape n and rate one. -/
theorem fluctuations (hf : Law 0 f) (hn : 0 < n) :
    ConvexOrder (sampling f) (fun x => -Real.log (f x) - shannon f)
      (JA.law n) (fun t => t - n) := by
  have hs : 0 < 1+(n:ℝ)*0 := by simp
  have h := hf.information_order hn hs
  rw [mu_log] at h
  rw [JA.law_cube hn]
  intro φ hφ hi hj
  have hw := (W_measurable n 0).aemeasurable (μ:=cube n)
  have he : (φ ∘ (fun x => -Real.log (f x)-shannon f)) =ᵐ[sampling f]
      (φ ∘ (fun x => information f x-mean f)) :=
    (centered_shannon hf hn hs).fun_comp φ
  erw [integral_map hw hj.aestronglyMeasurable,integral_congr_ae he]
  exact h φ hφ (hi.congr he)
    ((integrable_map_measure hj.aestronglyMeasurable hw).mp hj)

end Planar.JI
