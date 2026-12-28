import YPSupport

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YP
open Dimension NP NJ OP HG Ref
variable {n : ℕ} {R : Dir n → ℝ} {A W U : Set (Space n)}
  {S H B : ℕ → Set (Space n)} {D : ℕ → ℝ} {d u v c y s : ℝ}


theorem up_limit (hR : Integrable R (σ n))
    (ht : YR.Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*D j))
      (fun ω => d*R ω)) :
    Tendsto (fun j => up R (H j) (S j) (D j)) atTop (𝓝 (d*YJ.plus (σ n) R)) := by
  have he : (∫ ω, pick R (fun ω => d*R ω) ω ∂σ n)=d*YJ.plus (σ n) R := by
    rw [YJ.plus,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    unfold pick
    split
    next h => rw [max_eq_left h]
    next h => rw [max_eq_right (le_of_not_ge h),mul_zero]
  rw [←he]
  exact (pick_strong hR ht).integral

theorem down_limit (hR : Integrable R (σ n))
    (ht : YR.Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*D j))
      (fun ω => d*R ω)) :
    Tendsto (fun j => down R (H j) (S j) (D j)) atTop (𝓝 (-d*YJ.minus (σ n) R)) := by
  have he : (∫ ω, skip R (fun ω => d*R ω) ω ∂σ n)=-d*YJ.minus (σ n) R := by
    rw [YJ.minus,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    unfold skip
    split
    next h => rw [max_eq_right (neg_nonpos.mpr h),mul_zero]
    next h => rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),neg_mul_neg]
  rw [←he]
  exact (skip_strong hR ht).integral

/-- The angular projection at a reference level gives a supporting
inequality independent of the choice of comparison body. -/
theorem pointwise (hn : 0<n) (hR : Integrable R (σ n))
    (ha : ∀ᶠ j in atTop, PR.Solid (H j) ∧ 0∈interior (H j))
    (hs : ∀ᶠ j in atTop, PR.Solid (S j) ∧ 0∈interior (S j))
    (hw : ∀ᶠ j in atTop, PR.Solid (B j) ∧ 0∈interior (B j))
    (hd : ∀ j, 0<D j)
    (hu : Tendsto (fun j => up R (H j) (B j) (D j)) atTop (𝓝 u))
    (hv : Tendsto (fun j => down R (H j) (B j) (D j)) atTop (𝓝 v))
    (ht : YR.Strong (fun j ω => (power (S j) ω-power (H j) ω)/((n:ℝ)*D j))
      (fun ω => ((T s y)⁻¹-YH.q n s)*R ω)) (c : ℝ) :
    ∀ r<support n s c (YJ.plus (σ n) R) (YJ.minus (σ n) R) u v y,
      ∀ᶠ j in atTop, r<(HG.delta (S j) (B j)-
        c*(volume.real (S j)-volume.real (B j)))/D j := by
  intro r hr
  have hp := ((up_limit hR ht).sub hu).const_mul (YH.sign n s c y-c)
  have hm := ((down_limit hR ht).sub hv).const_mul (-YH.sign n s (-c) y-c)
  filter_upwards [ha,hs,hw,(hp.add hm).eventually_const_lt hr] with j hj hj' hj'' h
  exact h.trans_le (project hn hR hj.1 hj.2 hj''.1 hj''.2 hj'.1 hj'.2 (hd j) s c y)

end Planar.YP
