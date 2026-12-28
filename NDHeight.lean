import NDHeightClosed
import NDHeightLog

/-! The notation preceding Proposition 8.2, in every positive dimension.
The law uses uniform volume on the positive set, not density sampling. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Dimension
variable {n : ℕ} {s t : ℝ} {f : Space n → ℝ}

theorem Density.g_ratio (h : Density s f) (hs : 0 < s) (x : Space n) :
    g s f x = (f x / M f)^s :=
  (Real.div_rpow (h.nonneg x) (h.M_eq hs).1.le _).symm

theorem Density.height_profile (h : Density s f) (hs : 0 < s) (hn : 0 < n) :
    volume (positive f) < ∞ ∧ IsProbabilityMeasure (law s f) ∧
    (∀ᵐ t ∂law s f, t ∈ Ioc (0:ℝ) 1) ∧
    ConcaveOn ℝ (Icc (0:ℝ) 1) (D s f) ∧ Antitone (D s f) ∧
    Tendsto (D s f) (𝓝[>] 0) (𝓝 1) ∧
    (∃ z : ℝ, 0 ≤ z ∧ Tendsto (D s f) (𝓝[<] 1) (𝓝 z)) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, 1-t ≤ D s f t ∧ D s f t ≤ 1 ∧
      (law s f).real (Iio t) ≤ 1-(1-t)^n ∧ 1-(1-t)^n ≤ n*t) ∧
    (∀ y : ℝ, 0 < y → (law s f).real {t | y < -Real.log t} ≤ n*Real.exp (-y)) ∧
    (∀ q : ℝ, 0 < q → mStar (D s f) q ∈ Icc (0:ℝ) 1) :=
  ⟨h.support_finite hs,h.prob hs,h.support hs,(h.D_radius hs hn).concave,h.D_antitone hs,
    h.D_right_zero hs hn,h.D_left_one hs,
    fun t ht => ⟨h.D_lower hs hn ht,h.D_upper hs t,h.D_tail hs ht⟩,
    fun _ hy => h.neglog_tail hs hy,fun _ hq => h.D_mStar hs hn hq⟩

theorem Density.height_normalization (h : Density s f) (hs : 0 < s) :
    (∀ α < 1+s, 0 < qIndex s α ∧
      L n s f α = s^n * (n.factorial:ℝ) * area (positive f) * (M f)^(1-α) *
        Pn n (law s f) (qIndex s α) ∧
      Real.log (L n s f α) =
        Real.log (prefactor s f) + (1-α)*Real.log (M f) +
        Real.log (Pn n (law s f) (qIndex s α))) ∧
    AnalyticOnNhd ℝ (Height.moment (law s f)) (Ioi (-1:ℝ)) ∧
    AnalyticOnNhd ℝ (Pn n (law s f)) (Ioi (0:ℝ)) ∧
    (ConcaveOn ℝ (Iio (1+s)) (fun α => Real.log (L n s f α)) ↔
      ConcaveOn ℝ (Ioi (0:ℝ)) (fun q => Real.log (Pn n (law s f) q))) :=
  ⟨fun α hα => ⟨(qIndex_positive hs).mpr hα,h.L_normalized hs α,h.logL_normalized hs hα⟩,
   h.moment_analytic hs,h.Pn_analytic hs,h.logL_iff hs⟩

end Planar.Dimension