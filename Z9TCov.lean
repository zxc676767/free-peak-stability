import Z9TTail
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.Z9T
open ND Dimension JA
set_option maxHeartbeats 1400000
variable {n : ℕ} {f : Space n → ℝ} {x y t a b p q w : ℝ}
attribute [local instance] Z7.uprob
local notation "I" => Ioo (0:ℝ) 1

variable {X W : ℝ → ℝ}


theorem covariance {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : ∀ᵐ u ∂μ, u ∈ I)
    (hx : MonotoneOn X I) (hw : MonotoneOn W I)
    (ix : Integrable X μ) (iw : Integrable W μ)
    (ixw : Integrable (fun u => X u*W u) μ) :
    (∫ u, X u ∂μ)*(∫ u, W u ∂μ) ≤ μ.real univ * (∫ u, X u*W u ∂μ) := by
  let c := ∫ u, X u ∂μ
  let d := ∫ u, W u ∂μ
  let e := ∫ u, X u*W u ∂μ
  have hs : ∀ᵐ u ∂μ, X u*d + W u*c ≤ μ.real univ*(X u*W u)+e := by
    filter_upwards [hm] with u hu
    have he := integral_mono_ae ((iw.const_mul (X u)).add (ix.const_mul (W u)))
      ((integrable_const (X u*W u)).add ixw) (by
        filter_upwards [hm] with v hv
        simp only [Pi.add_apply]
        rcases le_total u v with h|h
        · linarith only [mul_nonneg (sub_nonneg.mpr (hx hu hv h)) (sub_nonneg.mpr (hw hu hv h))]
        linarith only [mul_nonneg (sub_nonneg.mpr (hx hv hu h)) (sub_nonneg.mpr (hw hv hu h))])
    simp only [Pi.add_apply,integral_add (iw.const_mul _) (ix.const_mul _),
      integral_add (integrable_const _) ixw,integral_const_mul,integral_const,smul_eq_mul] at he
    unfold d c e
    linarith only [he]
  have he := integral_mono_ae ((ix.mul_const d).add (iw.mul_const c))
    ((ixw.const_mul (μ.real univ)).add (integrable_const e)) hs
  simp only [Pi.add_apply,integral_add (ix.mul_const _) (iw.mul_const _),
    integral_add (ixw.const_mul _) (integrable_const _),integral_const_mul,
    integral_mul_const,integral_const,smul_eq_mul] at he
  change c*d+d*c ≤ μ.real univ*e+μ.real univ*e at he
  change c*d ≤ μ.real univ*e
  linarith only [he]

theorem covariance_tail (hx : Rank X) (hw : Rank W)
    (ixw : Integrable (fun u => X u*W u) unitM) (hp : p ∈ I) :
    tail X p*tail W p ≤ p*(1-p)*(∫ u, X u*W u ∂unitM) := by
  have hu : ∀ᵐ u ∂unitM, u ∈ I := ae_restrict_mem measurableSet_Ioo
  have hs (A : Set ℝ) := covariance (μ:=unitM.restrict A) (ae_restrict_of_ae hu)
    hx.mono hw.mono hx.int.integrableOn hw.int.integrableOn ixw.integrableOn
  have hl := hs (Iic p)
  have hr := hs (Ioi p)
  rw [hx.low,hw.low,measureReal_restrict_apply_univ,low_mass hp] at hl
  rw [measureReal_restrict_apply_univ,high_mass hp] at hr
  rw [←split ixw p]
  unfold tail
  unfold tail at hl
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2.le),
    mul_le_mul_of_nonneg_left hr hp.1.le]

theorem square_difference (hx : Rank X) (hw : Rank W)
    (hx₂ : Integrable (fun u => X u^2) unitM)
    (hw₂ : Integrable (fun u => W u^2) unitM)
    (hc : MonotoneOn (fun u => W u-X u) I) (hp : p ∈ I) :
    tail W p^2-p*(1-p)*((∫ u, W u^2 ∂unitM)-(∫ u, X u^2 ∂unitM)) ≤ tail X p^2 := by
  have hd : Rank (fun u => W u-X u) :=
    ⟨hc,hw.int.sub hx.int,by rw [integral_sub hw.int hx.int,hw.zero,hx.zero,sub_zero]⟩
  have hs : Rank (fun u => W u+X u) :=
    ⟨fun _ h _ h' e => add_le_add (hw.mono h h' e) (hx.mono h h' e),
      hw.int.add hx.int,by rw [integral_add hw.int hx.int,hw.zero,hx.zero,add_zero]⟩
  have he : (fun u => (W u-X u)*(W u+X u)) = fun u => W u^2-X u^2 := by ext; ring
  have hi : Integrable (fun u => (W u-X u)*(W u+X u)) unitM := by
    rw [he]; exact hw₂.sub hx₂
  have ht := covariance_tail hd hs hi hp
  unfold tail at ht ⊢
  rw [he,integral_sub hw₂ hx₂,integral_sub hw.int.integrableOn hx.int.integrableOn,
    integral_add hw.int.integrableOn hx.int.integrableOn] at ht
  linarith only [ht]

end Planar.Z9T