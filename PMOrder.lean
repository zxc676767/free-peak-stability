import PMIntegral
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace Planar.PM
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {μ : Measure Ω}
  {q γ : Ω → ℝ} {N : Ω → Γ} {V : Γ → ℝ} {C R : ℝ} {A B : Set Γ}

variable [SFinite μ]

/-- Affine inequalities on every measurable subset of a specified group of
fibres descend to the conditional mean throughout that group. -/
theorem Weight.affine_on (h : Weight μ q) (hN : AEMeasurable N μ)
    (hm : AEMeasurable γ μ) (hb : ∀ᵐ x ∂μ, |γ x|≤R)
    (hB : MeasurableSet B) (a b : ℝ)
    (ht : ∀ A, MeasurableSet A → A⊆B → (∫ x in N ⁻¹' A, q x*(a*γ x+b) ∂μ)≤0) :
    ∀ᵐ x ∂μ, N x∈B → a*mean q hN γ x+b≤0 := by
  letI := h.finite
  let β := mean q hN γ
  have hm' : StronglyMeasurable[MeasurableSpace.comap (hN.mk N) inferInstance] β :=
    stronglyMeasurable_condExp
  obtain ⟨f,hf,he⟩ := hm'.exists_eq_measurable_comp
  let A := B ∩ {p | 0<a*f p+b}
  have ha : MeasurableSet A := hB.inter (measurableSet_lt measurable_const
    ((measurable_const.mul hf.measurable).add measurable_const))
  let S := (hN.mk N) ⁻¹' A
  have hs : MeasurableSet S := hN.measurable_mk ha
  let g := fun x => a*β x+b
  have hi : Integrable β (weighted μ q) := integrable_condExp
  have hj : Integrable g (weighted μ q) := (hi.const_mul a).add (integrable_const b)
  have hh (x) (hx : x∈S) : 0<g x := by
    unfold g
    rw [he]
    exact hx.2
  have hn : 0 ≤ᵐ[(weighted μ q).restrict S] g :=
    (ae_restrict_mem hs).mono fun _ hx => (hh _ hx).le
  have hz : (∫ x in S, g x ∂weighted μ q)=0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    exact (h.set_eq hN hm hb ha a b).trans_le (ht _ ha inter_subset_left)
  have heq := (ae_restrict_iff' hs).mp
    ((setIntegral_eq_zero_iff_of_nonneg_ae hn hj.integrableOn).mp hz)
  filter_upwards [hN.ae_eq_mk,h.ae_iff.mp heq] with x hx h₁
  intro hx'
  change g x≤0
  by_contra! hpos
  have hs' : x∈S := by
    refine ⟨hx ▸ hx',?_⟩
    unfold g at hpos
    rw [he] at hpos
    exact hpos
  exact (ne_of_gt hpos) (h₁ hs')

theorem Weight.upper_on (h : Weight μ q) (hN : AEMeasurable N μ)
    (hm : AEMeasurable γ μ) (hb : ∀ᵐ x ∂μ, |γ x|≤R)
    (hB : MeasurableSet B)
    (ht : ∀ A, MeasurableSet A → A⊆B → (∫ x in N ⁻¹' A, q x*(γ x-C) ∂μ)≤0) :
    ∀ᵐ x ∂μ, N x∈B → mean q hN γ x≤C := by
  have hu := h.affine_on hN hm hb hB 1 (-C)
    (by simpa only [one_mul,← sub_eq_add_neg] using ht)
  simpa only [one_mul,← sub_eq_add_neg,sub_nonpos] using hu

theorem Weight.lower_on (h : Weight μ q) (hN : AEMeasurable N μ)
    (hm : AEMeasurable γ μ) (hb : ∀ᵐ x ∂μ, |γ x|≤R)
    (hB : MeasurableSet B)
    (ht : ∀ A, MeasurableSet A → A⊆B → 0≤(∫ x in N ⁻¹' A, q x*(γ x-C) ∂μ)) :
    ∀ᵐ x ∂μ, N x∈B → C≤mean q hN γ x := by
  have hu := h.affine_on hN hm hb hB (-1) C (by
    intro A ha hab
    simp only [show ∀ x, (-1:ℝ)*γ x+C= -(γ x-C) from fun x => by ring,mul_neg,integral_neg]
    exact neg_nonpos.mpr (ht A ha hab))
  filter_upwards [hu] with x hx
  exact fun he => by linarith only [hx he]

end Planar.PM
