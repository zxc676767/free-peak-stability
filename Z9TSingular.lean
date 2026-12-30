import Z9TCov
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


private theorem covariance_on {S : Set ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : ∀ᵐ u ∂μ, u ∈ S)
    (hx : MonotoneOn X S) (hw : MonotoneOn W S)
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

/-- A is the mass outside the rank representation and B is its first
moment. The condition X(u) A ≤ B allows the missing mass to be charged
to the upper piece of any rank split. No endpoint quantile is used. -/
theorem singular {S : Set ℝ} {A B d : ℝ} (hx : Rank X)
    (hw : MonotoneOn W S) (hs : ∀ᵐ u ∂unitM, u ∈ S)
    (iw : Integrable W unitM) (ixw : Integrable (fun u => X u*W u) unitM)
    (hw₀ : (∫ u, W u ∂unitM) = -A)
    (he : (∫ u, X u*W u ∂unitM) = d-B)
    (ho : ∀ᵐ u ∂unitM, X u*A ≤ B) (hp : p ∈ I) :
    -(∫ u in Iic p, W u ∂unitM)*tail X p ≤ p*(1-p)*d := by
  have hu : ∀ᵐ u ∂unitM, u ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc (T : Set ℝ) := covariance_on (μ:=unitM.restrict T) (S:=I ∩ S)
    (ae_restrict_of_ae (hu.and hs)) (hx.mono.mono inter_subset_left)
    (hw.mono inter_subset_right) hx.int.integrableOn iw.integrableOn ixw.integrableOn
  have hl := hc (Iic p)
  have hr := hc (Ioi p)
  rw [hx.low,measureReal_restrict_apply_univ,low_mass hp] at hl
  rw [measureReal_restrict_apply_univ,high_mass hp] at hr
  have ha := integral_mono_ae ((hx.int.integrableOn (s:=Ioi p)).mul_const A)
    (integrable_const B) (ae_restrict_of_ae ho)
  rw [integral_mul_const,setIntegral_const,high_mass hp,smul_eq_mul] at ha
  have hw' := (split iw p).trans hw₀
  have he' := (split ixw p).trans he
  unfold tail at hl hw' he' ⊢
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2.le),
    mul_le_mul_of_nonneg_left hr hp.1.le,mul_le_mul_of_nonneg_left ha hp.1.le,
    congrArg (fun z : ℝ => p*(∫ u in Ioi p, X u ∂unitM)*z) hw',
    congrArg (fun z : ℝ => p*(1-p)*z) he']

end Planar.Z9T