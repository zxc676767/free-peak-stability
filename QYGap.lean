import QYDensity

/-! The quadratic remainder as a squared distance between quantiles. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.QY
variable {q r H u t a c : ℝ} {f z D : ℝ → ℝ}

variable {E : ℝ → ℝ}

theorem reverseQ_cont (h : Radius D) (hq : 0 < q) :
    ContinuousOn (reverseQ D q) (Ioo 0 1) := by
  apply ContinuousOn.congr (f:=Y D ∘ V q) _ (fun u hu => quantile_radius h hq hu)
  apply (Y_cont h).comp _ (fun _ hu => V_mem hq hu)
  exact fun x hx => (Real.continuousAt_rpow_const x (1/(q+1))
      (Or.inl hx.1.ne')).continuousWithinAt

theorem reverseQ_ae_iff (hd : Radius D) (he : Radius E) (hq : 0 < q) :
    reverseQ D q =ᵐ[unitM] reverseQ E q ↔
      ∀ t ∈ Ioo (0:ℝ) 1, D t = E t := by
  rw [← quantile_eq_iff hd he hq]
  constructor
  · intro h t ht
    exact Measure.eqOn_Ioo_of_ae_eq volume h (reverseQ_cont hd hq) (reverseQ_cont he hq) ht
  · intro h
    exact (ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono h

theorem reverseQ_gap (hm : MinCandidate q r H a c) (hq : 0 < q)
    (hd : Radius D) (hp : Prescribed D q r H) :
    let g := fun u => (reverseQ D q u - reverseQ (bent a c) q u)^2
    Integrable g unitM ∧
    radiusW D q - radiusW (bent a c) q =
      (∫ u, g u ∂unitM) + 2*c*contact q a (fun t => (1-D t)/t) ∧
    (∫ u, g u ∂unitM) ≤ radiusW D q - radiusW (bent a c) q := by
  have hb := bent_radius hm.knot hm.slope hm.cap
  let g := fun u => (reverseQ D q u - reverseQ (bent a c) q u)^2
  have hg (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      g u = (Y D (V q u)-Y (bent a c) (V q u))^2 := by
    unfold g reverseQ
    rw [quantile_radius hd hq hu,quantile_radius hb hq hu]
  have hg' : g =ᵐ[unitM] (fun u => (Y D (V q u)-Y (bent a c) (V q u))^2) :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono hg
  have hi : Integrable g unitM := by
    letI : IsProbabilityMeasure unitM := by constructor; simp [unitM, Real.volume_Ioo]
    have hn := ((Y_nice hd).sub (Y_nice hb)).sq
    obtain ⟨M,hM⟩ := hn.bdd
    apply Integrable.congr _ hg'.symm
    refine (integrable_const M).mono' (hn.meas.comp (V_meas q)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]
    exact hM _ (V_mem hq hu)
  have e : (∫ u, g u ∂unitM) = piM q (fun t => ((1-D t)/t - c*hinge a t)^2) := by
    rw [integral_congr_ae hg',unitM,power_interval (by positivity : 0 < q+1),piM]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [add_sub_cancel_right,V_inverse hq ht.1,Y_eq _ ht,Y_eq _ ht,
      bent_eq _ _ ht.1,sub_sub_cancel,mul_div_cancel_left₀ _ ht.1.ne']
    ring
  dsimp only
  refine ⟨hi,?_⟩
  change _ = (∫ u, g u ∂unitM) + _ ∧ (∫ u, g u ∂unitM) ≤ _
  rw [e]
  exact hm.gap hq hd hp

end Planar.QY

