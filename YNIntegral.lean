import YBIntegral
import YMCharge
import ZTIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YN
open Dimension ND NP NJ OQ OR HG BL Ref OX YR

variable {n : ℕ} {s B C : ℝ} {R : Dir n → ℝ} {H : ℕ → Dir n → ℝ}
  {U V P Q : ℕ → ℝ → ℝ}

theorem integrate {L : ℝ → ℝ} (hL : IntegrableOn L (Ioi 0))
    (hi : ∀ᶠ j in atTop, IntegrableOn (U j) (Ioi 0) ∧ IntegrableOn (V j) (Ioi 0))
    (hb : ∀ᶠ j in atTop, ∀ y>0, |U j y| + |V j y| ≤ L y)
    (hd : ∀ y>0, Tendsto (fun j => U j y - V j y) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ y in Ioi 0, U j y) - (∫ y in Ioi 0, V j y)) atTop (𝓝 0) := by
  have he : Tendsto (fun j => ∫ y in Ioi 0, U j y-V j y) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence L ?_ ?_ hL ?_
    · exact hi.mono fun _ hj => (hj.1.sub hj.2).aestronglyMeasurable
    · filter_upwards [hb] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (hj y hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hd y hy
  rw [integral_zero] at he
  exact he.congr' (hi.mono fun _ hj => integral_sub hj.1 hj.2)

def proxy (n : ℕ) (s : ℝ) (R H : Dir n → ℝ) (y : ℝ) :=
  Real.exp (-y)*(T s y^n*(∫ ω, |YB.traceFn n s R H y ω| ∂σ n))
def drift (n : ℕ) (s : ℝ) (R H : Dir n → ℝ) (y : ℝ) :=
  Real.exp (-y)*(T s y^n*(∫ ω, YB.traceFn n s R H y ω ∂σ n))

theorem proxy_bounds (n : ℕ) (s : ℝ) {R : Dir n → ℝ} (hR : Integrable R (σ n)) {H : Dir n → ℝ}
    (hH : Integrable H (σ n)) (hh : (∫ ω, |H ω| ∂σ n)≤B) {y : ℝ} (hy : 0<y) :
    |drift n s R H y| ≤ |proxy n s R H y| ∧
    |proxy n s R H y| ≤ proxy n s R 0 y + XT.w n s y * B := by
  have hp := Real.exp_pos (-y)
  have ht := pow_pos (T_pos s hy) n
  have h₁ := YB.trace_int hR hH n s y
  have h₂ := YB.trace_int hR (show Integrable (0 : Dir n → ℝ) (σ n) from integrable_zero ..) n s y
  unfold proxy drift
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hp,
    abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ht.le) hp.le
  unfold XT.w
  rw [mul_assoc _ (T s y^n) B,←mul_add,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply le_trans _ (add_le_add_left hh _)
  rw [←integral_add h₂.abs hH.abs]
  refine integral_mono h₁.abs (h₂.abs.add hH.abs) ?_
  intro ω
  simp only [Pi.add_apply,YB.traceFn,Pi.zero_apply,sub_zero]
  exact abs_sub _ _

theorem compare (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hR : Integrable R (σ n))
    (hH : ∀ᶠ j in atTop, Integrable (H j) (σ n) ∧ (∫ ω, |H j ω| ∂σ n)≤B)
    (hi : ∀ᶠ j in atTop, IntegrableOn (U j) (Ioi 0) ∧ IntegrableOn (V j) (Ioi 0))
    (hu : ∀ᶠ j in atTop, ∀ y>0, |V j y| ≤ |U j y| ∧
      |U j y| ≤ Real.exp (-y)*(C*(1+T s y^n)))
    (ht : ∀ y>0, Tendsto (fun j => U j y-proxy n s R (H j) y) atTop (𝓝 0) ∧
      Tendsto (fun j => V j y-drift n s R (H j) y) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ y in Ioi 0, U j y) -
      (∫ y in Ioi 0, proxy n s R (H j) y)) atTop (𝓝 0) ∧
    Tendsto (fun j => (∫ y in Ioi 0, V j y) -
      (∫ y in Ioi 0, drift n s R (H j) y)) atTop (𝓝 0) := by
  have hL := (ZT.majorant hs C).add ((YB.height_abs_int hn hs hR
    (show Integrable (0 : Dir n → ℝ) (σ n) from integrable_zero ..)).add ((XT.w_int hs).mul_const B))
  constructor
  · refine integrate hL ((hi.and hH).mono fun _ hj =>
      ⟨hj.1.1,YB.height_abs_int hn hs hR hj.2.1⟩) ?_ (fun y hy => (ht y hy).1)
    filter_upwards [hu,hH] with j hj hg y hy
    exact add_le_add (hj y hy).2 (proxy_bounds n s hR hg.1 hg.2 hy).2
  refine integrate hL ((hi.and hH).mono fun _ hj =>
    ⟨hj.1.2,YB.height_signed_int hn hs hR hj.2.1⟩) ?_ (fun y hy => (ht y hy).2)
  filter_upwards [hu,hH] with j hj hg y hy
  have hb := proxy_bounds n s hR hg.1 hg.2 hy
  exact add_le_add ((hj y hy).1.trans (hj y hy).2) (hb.1.trans hb.2)

end Planar.YN
