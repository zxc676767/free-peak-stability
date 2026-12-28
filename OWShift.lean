import OWVelocity
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OW
open OP
variable {n : ℕ} {r R a x h y z α c β ε d D : ℝ}
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {X H Y : Ω → ℝ}


variable {U V W : ℕ → Ω → ℝ} {A B δ : ℕ → ℝ} {f : Ω → ℝ}

theorem displacement (hd : 0<d) (hX : Continuous X) (hH : Continuous H)
    (hf : MemLp f 2 μ) (he : err μ X H (2*d) f ≤ 1) :
    (∫ w, (H w-X w)^2 ∂μ) ≤ (8*(1+∫ w, f w^2 ∂μ))*d^2 := by
  have h := (((hH.sub hX).div_const (2*d)).memLp_of_hasCompactSupport
      (μ:=μ) (p:=2) (HasCompactSupport.of_compactSpace _)).sub hf
  have hi : Integrable (fun w => ((H w-X w)/(2*d)-f w)^2) μ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.1).mp h
  have hj : Integrable (fun w => f w^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have hk := ((hH.sub hX).pow 2).integrable_of_hasCompactSupport (μ:=μ)
    (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono hk (((hi.add hj).const_mul 8).mul_const (d^2))
    (fun w => by
      change (H w-X w)^2 ≤ 8*(((H w-X w)/(2*d)-f w)^2+f w^2)*d^2
      have e : 8*(((H w-X w)/(2*d)-f w)^2+f w^2)*d^2 =
          (H w-X w)^2 + (H w-X w-4*d*f w)^2 := by field_simp; ring
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _))
  simp only [Pi.add_apply] at ht
  erw [integral_mul_const,integral_const_mul,integral_add hi hj] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add he le_rfl) (by norm_num)) (sq_nonneg _))

theorem propagation (hn : 0<n) (hr : 0<r) (hR : 0<R) (ha : 0<a)
    (hd : ∀ j, 0<δ j) (hD : 0<D)
    (hdata : ∀ᶠ j in atTop,
      a ≤ A j ∧ A j ≤ 1 ∧ Continuous (U j) ∧ Continuous (V j) ∧ Continuous (W j) ∧
      (∫ w, U j w^n ∂μ) = c ∧ (∫ w, V j w^n ∂μ) = c ∧ (∫ w, W j w^n ∂μ) = c ∧
      (1-B j^n)*c ≤ D*δ j^2 ∧ ∀ w, |W j w|≤R)
    (hray : ∀ ε>0, ∀ᶠ j in atTop, ∀ w, r ≤ U j w ∧ U j w ≤ R ∧ 0 < V j w ∧
      |V j w-U j w|≤a*r ∧ r ≤ B j*W j w ∧
      0 ≤ gap (A j) (B j) (U j) (V j) (W j) w ∧
      gap (A j) (B j) (U j) (V j) (W j) w ≤ ε)
    (hb : Tendsto (fun j => (1-B j)/δ j) atTop (𝓝 0))
    (hf : MemLp f 2 μ)
    (he : Tendsto (fun j => err μ (U j) (V j) (2*δ j) f) atTop (𝓝 0)) :
    Tendsto (fun j => err μ (U j) (W j) (2*δ j/A j) f) atTop (𝓝 0) := by
  have h' := gap_limit (μ:=μ) (n:=n) (c:=c) hn hr hR ha hd
    (hD.trans_le (le_max_left D (8*(1+∫ w, f w^2 ∂μ)))) (A:=A) (B:=B)
    (U:=U) (V:=V) (W:=W)
  have hg := h' (by
    filter_upwards [hdata,he.eventually_lt_const zero_lt_one] with j hj hj'
    obtain ⟨h₁,_,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈.trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (sq_nonneg _)),(displacement (hd j) h₂ h₃ hf hj'.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩) hray
  have ht := ((he.const_mul 2).add hg).add
    (((hb.pow 2).mul_const (R^2)).const_mul (μ.real univ))
  simp only [mul_zero,zero_add,zero_pow (by decide : 2≠0),zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_ ht
  filter_upwards [hdata] with j hj
  obtain ⟨h₁,h₁',h₂,h₃,h₄,_,_,_,_,h₅⟩ := hj
  exact velocity_integral (hd j) (ha.trans_le h₁) h₁' h₂ h₃ h₄ h₅ hf
end Planar.OW
