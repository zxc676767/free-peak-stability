import PHGeometry

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PH
open Dimension NP NJ LP KL.Plane ND JS
variable {K X₀ P J : Set (Space 2)} {e : KG.E ≃L[ℝ] Space 2}
  {z : Space 2} {s u v p g k c a d : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : LP.Data μ} {w : Ω → ℝ}
  {F : ℕ → Space 2 → ℝ} {m : ℕ → LH.Map₂} {o b₀ : ℕ → Space 2}
  {U : Dual 2 → ℝ} {A L : ℝ → ℝ}

/-- Realize the weighted surface test without changing the center of the
limit sequence. The mixed response is the signed integral, not just its bound. -/
theorem dual (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hr : 0 < p+g) (hw : Weight μ w (p+g)) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*p)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ p+k) :
    ∃ P J, Pair X₀ P J p g k ∧ 0 ∈ P ∧ M.test e w P ∧
      LH.Summand X₀ P (p+g) ∧ OC.response s u v U P = (∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v ∧
      |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ LH.length X₀ P ∧
      LH.length X₀ P ≤ min p (Real.sqrt (g*k)) := by
  have hk := LH.body ht.2.2.2.2.2.1
  have hv := ht.2.2.2.2.2.2.1
  have hK : LH.Body (center X₀ z) := by rw [center_move]; exact move_body hk z
  have hV : volume.real (center X₀ z) = 1 := by rw [center_move,move_vol,hv]
  have h₀ : (0:Space 2) ∈ center X₀ z := by rw [center_move]; exact move_mem hz
  obtain ⟨P,J,hP,hJ,hp,_,htest,hp',hsum,hj⟩ :=
    M.dual hK hV h₀ he hsurf hr hw hb hm hc
  have hh : Pair (center X₀ z) P J p g k := ⟨hP,hJ,hp',hsum,hj⟩
  have hh' := hh.unshift
  have hs' := hh'.summand hk hr.le
  have heq := tendsto_nhds_unique (OC.limit_view hs h ht hP) (OC.converges hs h ht hw htest)
  refine ⟨P,_,hh',hp,htest,hs',heq,?_,hh'.length hk hv hr.le⟩
  rw [← heq]
  exact OC.bound hs h ht hP hr.le hs'

theorem bound (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hr : 0 < p+g) (hw : Weight μ w (p+g)) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*p)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ p+k) :
    |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ min p (Real.sqrt (g*k)) := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂⟩ := dual hs h ht hz he hsurf hr hw hb hm hc
  exact h₁.trans h₂

/-- This version also covers vanishing multiplier bounds, in particular
the endpoints of the quantile interval. -/
theorem bound_all (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v)
    (ht : OC.Limit s u v F m o b₀ X₀ U) (hz : z ∈ X₀)
    (he : MeasurePreserving e volume volume) (hsurf : M.surface e (center X₀ z))
    (hw : Weight μ w (p+g)) (hb : M.balanced w)
    (hm : (∫ ω, w ω * M.obs (e ⁻¹' center X₀ z) ω ∂μ) = 2*p)
    (hc : ∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' center X₀ z) ω → w ω ≤ p+k) :
    |(∫ ω, OC.act M e w U ω ∂μ) / OC.width s u v| ≤ min p (Real.sqrt (g*k)) := by
  rcases lt_or_ge 0 (p+g) with hr|hr
  · exact bound hs h ht hz he hsurf hr hw hb hm hc
  have hzero (f : Ω → ℝ) : (∫ ω, w ω*f ω ∂μ) = 0 := by
    rw [← integral_zero Ω ℝ (μ:=μ)]
    apply integral_congr_ae
    filter_upwards [hw.bounds] with ω hω
    rw [le_antisymm (hω.2.trans hr) hω.1,zero_mul]
  rw [hzero] at hm
  unfold OC.act
  rw [hzero,zero_div,abs_zero]
  exact le_min (by linarith only [hm]) (Real.sqrt_nonneg _)

theorem Pair.residuals (h : Pair K P J p g k) (hk : LH.Body K)
    (hv : volume.real K = 1) (hr : 0 ≤ p+g) {t : ℝ} (ht : |t| ≤ LH.length K P) :
    let E := (LH.length K P)^2 - t^2
    0 ≤ E ∧ p^2-t^2 = volume.real P + E ∧
      g*k-t^2 = (p+k)*mixed J K - mixed J P + E := by
  intro E
  obtain ⟨h₁,h₂⟩ := LH.residuals hk h.left h.right hv h.mass hr h.split k
  refine ⟨sub_nonneg.mpr ?_,?_,?_⟩
  · rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  · unfold E
    linarith only [h₁]
  unfold E
  linarith only [h₂]

end Planar.PH
