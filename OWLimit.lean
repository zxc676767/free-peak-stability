import OWIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open OP
variable {n : ℕ} {r R a x h y z α c β ε d D : ℝ}
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X H Y : Ω → ℝ}


variable {U V W : ℕ → Ω → ℝ} {A B δ : ℕ → ℝ}
theorem gap_limit (hn : 0<n) (hr : 0<r) (hR : 0<R) (ha : 0<a)
    (hd : ∀ j, 0<δ j) (hD : 0<D)
    (hdata : ∀ᶠ j in atTop,
      a ≤ A j ∧ Continuous (U j) ∧ Continuous (V j) ∧ Continuous (W j) ∧
      (∫ w, U j w^n ∂μ) = c ∧ (∫ w, V j w^n ∂μ) = c ∧ (∫ w, W j w^n ∂μ) = c ∧
      (1-B j^n)*c ≤ D*δ j^2 ∧ (∫ w, (V j w-U j w)^2 ∂μ) ≤ D*δ j^2)
    (hray : ∀ ε>0, ∀ᶠ j in atTop, ∀ w, r ≤ U j w ∧ U j w ≤ R ∧ 0 < V j w ∧
      |V j w-U j w|≤a*r ∧ r ≤ B j*W j w ∧
      0 ≤ gap (A j) (B j) (U j) (V j) (W j) w ∧
      gap (A j) (B j) (U j) (V j) (W j) w ≤ ε) :
    Tendsto (fun j => (∫ w, (gap (A j) (B j) (U j) (V j) (W j) w)^2 ∂μ)/δ j^2)
      atTop (𝓝 0) := by
  set p := R^n*penalty n/(a*r)^2
  have hp : 0≤p := by have := penalty_nn n; unfold p; positivity
  set k := r^(n-1)
  have hk : 0<k := by unfold k; positivity
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  set η := e*k/(2*(D+p*D))
  have hη : 0<η := by unfold η; positivity
  filter_upwards [hdata,hray η hη] with j h hj
  obtain ⟨hα,hU,hV,hW,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hu := integral_gap hn hr ha hα hU hV hW h₁ h₂ h₃ hj
  have hδ := hd j
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)),div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hk.le
  refine hu.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add h₄ (mul_le_mul_of_nonneg_left h₅ hp)) hη.le).trans_lt ?_)
  change η*(D*δ j^2+p*(D*δ j^2)) < k*(e*δ j^2)
  rw [show η*(D*δ j^2+p*(D*δ j^2))=k*(e*δ j^2)/2 by
    unfold η; field_simp; ring]
  exact half_lt_self (by positivity)
end Planar.OW
