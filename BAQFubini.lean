import ICYVolume
import ICYWeight
import YBIntegral

noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension NP NJ Ref
variable {n : ℕ} {s : ℝ} {K : Set (Space n)} {A B C : ℕ → Set (Space n)}
  {F : Dir n → ℝ} {p : Space n} {δ : ℕ → ℝ}

theorem trial_integrable (hn : 0<n) (h : OP.Aligned K A B C δ F)
    (hp : p∈K) (s c b : ℝ) (x : Space n) :
    Integrable (ICY.trial K p s c (ICY.raw K F b x)) (σ n) := by
  have hi := ICY.raw_int hn h.body h.center (h.square.integrable (by norm_num)) b x
  have hm := (ICW.mask_compact h.center h.body p).measurableSet
  exact ICX.combine_int h.body h.center hp (ICY.alpha_int hi hm s c) (ICY.slope_int hi hm s c)

theorem trial_int (hn : 0<n) (h : OP.Aligned K A B C δ F)
    (hp : p∈K) (s c b : ℝ) (x : Space n) :
    Integrable (fun ω => OP.power K ω * ICY.trial K p s c (ICY.raw K F b x) ω) (σ n) :=
  ICX.mul_continuous (trial_integrable hn h hp s c b x) (ICX.radial_cont h.body h.center)

/-- Fubini for the exact angular trial with a possibly boundary peak.
The radial factor is included once in the angular measure. -/
theorem integrate (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : OP.Aligned K A B C δ F)
    (hp : p∈K) (c b : ℝ) (x : Space n) :
    let R := ICY.raw K F b x
    let L := ICY.trial K p s c R
    IntegrableOn (fun y => Real.exp (-y) * (T s y)^n / FG.J n s 0 *
      (∫ ω, OP.power K ω * |R ω / T s y - L ω| ∂σ n)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-y) * (T s y)^n / FG.J n s 0 *
      (∫ ω, OP.power K ω * |R ω / T s y - L ω| ∂σ n)) =
      ∫ ω, ICY.actual K p s c R ω ∂IBF.weight K := by
  intro R L
  haveI : IsFiniteMeasure (IBF.weight K) :=
    isFiniteMeasure_withDensity_ofReal (OP.power_mass hn h.body h.center).1.2
  let H := fun ω => L ω - YH.q n s * R ω
  have hR : Integrable R (IBF.weight K) := (ICX.weight_int_iff h.body h.center).mpr
    (ICY.raw_int hn h.body h.center (h.square.integrable (by norm_num)) b x)
  have hL : Integrable L (IBF.weight K) := (ICX.weight_int_iff h.body h.center).mpr
    (trial_integrable hn h hp s c b x)
  have hH : Integrable H (IBF.weight K) := hL.sub (hR.const_mul _)
  have he (y : ℝ) :
      Real.exp (-y) * (T s y)^n / FG.J n s 0 *
      (∫ ω, OP.power K ω * |R ω / T s y - L ω| ∂σ n) =
      Real.exp (-y) * (T s y^n * ∫ ω, |YB.traceFn n s R H y ω| ∂IBF.weight K) / FG.J n s 0 := by
    have h₀ (ω : Dir n) : YB.traceFn n s R H y ω = R ω / T s y - L ω := by
      unfold YB.traceFn H
      ring
    simp_rw [ICX.weight_integral h.body h.center,h₀]
    ring
  simp_rw [he]
  constructor
  · exact (YB.height_abs_int hn hs hR hH).div_const _
  rw [integral_div,YB.mass_abs hn hs hR hH,mul_div_cancel_right₀ _ (FG.J_pos hs).ne']
  rfl

theorem fubini_int (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : OP.Aligned K A B C δ F)
    (hp : p∈K) (c b : ℝ) (x : Space n) :
    let R := ICY.raw K F b x
    let L := ICY.trial K p s c R
    IntegrableOn (fun y => Real.exp (-y) * (T s y)^n / FG.J n s 0 *
      (∫ ω, OP.power K ω * |R ω / T s y - L ω| ∂σ n)) (Ioi 0) :=
  (integrate hn hs h hp c b x).1

theorem fubini (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : OP.Aligned K A B C δ F)
    (hp : p∈K) (c b : ℝ) (x : Space n) :
    let R := ICY.raw K F b x
    let L := ICY.trial K p s c R
    (∫ y in Ioi (0:ℝ), Real.exp (-y) * (T s y)^n / FG.J n s 0 *
      (∫ ω, OP.power K ω * |R ω / T s y - L ω| ∂σ n)) =
      ∫ ω, ICY.actual K p s c R ω ∂IBF.weight K :=
  (integrate hn hs h hp c b x).2

end Planar.BAQ
