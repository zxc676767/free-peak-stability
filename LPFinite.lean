import LPContact

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LP
open KG KL
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Set E} {Y : E →ₗ[ℝ] ℝ} {X : ℝ → E} {p q t : ℝ}

open Dimension KL.Plane
variable {K P J B T : Set (Space 2)} {R p k g : ℝ}

open ND BP Ref CX JS JGTV
variable {s u v ε : ℝ}

/-- Uniform estimate on actual density levels, allowing a surface multiplier to
depend on the density. The tests and complementary body are constructed here. -/
theorem finite (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (he : 0<ε) :
    ∀ᶠ f in near 2 s, ∀ (z : Space 2),
    let K := H s u v f z v
    0∈K → ∀ (e : E ≃L[ℝ] Space 2), MeasurePreserving e volume volume →
    ∀ (M : Data μ), M.surface e K →
    ∀ w p g k, 0<p+g → Weight μ w (p+g) → M.balanced w →
    (∫ ω, w ω * M.obs (e ⁻¹' K) ω ∂μ) = 2*p →
    (∀ᵐ ω ∂μ, 0 < M.obs (e ⁻¹' K) ω → w ω ≤ p+k) →
    ∃ P, LH.Body P ∧ M.test e w P ∧
      LH.score s u v f z P ≤ min p (Real.sqrt (g*k))+ε*(p+g) := by
  filter_upwards [near_data 2 s,near_cross (by decide) hs h,LH.finite_dual hs h he]
    with f hf hk hq
  intro z K hz e hm M hM w p g k hr hw hb hmean hc
  have hK : PR.Solid K := HG.body_solid hf.1 (scale_pos hf.1 hk.1)
    hk.2.1 z (MT.T_mem s (h.lo.trans h.hi))
  have hv := (H_unit hf.1 (by decide) h.lo h.hi hk.1 z).2
  obtain ⟨P,J,hP,hJ,_,_,ht,hmix,hsum,hineq⟩ :=
    M.dual (LH.body hK) hv hz hm hM hr hw hb hmean hc
  exact ⟨P,hP,ht,hq z P J p g k hP hJ hr.le hmix hsum hineq⟩

end Planar.LP
