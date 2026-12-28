import XTFatou
import XTWeight

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref
variable {t M : ℝ} {W g : ℝ → ℝ} {e : ℕ → ℝ → ℝ}

def halves (t : ℝ) := (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioi t))

def pair (W f : ℝ → ℝ) (p : ℝ × ℝ) := f p.1 * W p.2 + W p.1 * f p.2

theorem pair_int (ht : 0<t) (hW : IntegrableOn W (Ioi 0))
    (hL : (∫ y in Ioc 0 t, W y) = M) (hR : (∫ z in Ioi t, W z) = M)
    (hg : IntegrableOn g (Ioi 0)) :
    Integrable (pair W g) (halves t) ∧
    (∫ p, pair W g p ∂halves t) = M*(∫ y in Ioi 0, g y) := by
  have hl := (hg.mono_set (Ioc_subset_Ioi_self (b:=t))).mul_prod
    (hW.mono_set (Ioi_subset_Ioi ht.le))
  have hr := (hW.mono_set (Ioc_subset_Ioi_self (b:=t))).mul_prod
    (hg.mono_set (Ioi_subset_Ioi ht.le))
  refine ⟨hl.add hr,?_⟩
  unfold pair halves
  rw [integral_add hl hr,integral_prod_mul,integral_prod_mul,hL,hR,split ht hg]
  ring

theorem halves_mem (t : ℝ) : ∀ᵐ p ∂halves t, p.1∈Ioc 0 t ∧ p.2∈Ioi t :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))

theorem pair_nn (ht : 0<t) (hw : ∀ y : ℝ, 0<y → 0<W y)
    (hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤g y) :
    ∀ᵐ p ∂halves t, 0≤pair W g p := by
  have hl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self (b:=t)) hp
  have hr := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht.le) hp
  filter_upwards [halves_mem t,Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae hr] with p h h₁ h₂
  exact add_nonneg (mul_nonneg h₁ (hw _ (ht.trans h.2)).le)
    (mul_nonneg (hw _ h.1.1).le h₂)

theorem cross_pointwise (ht : 0<t) (hw : ∀ y : ℝ, 0<y → 0<W y)
    (h : ∀ y∈Ioc 0 t, ∀ z∈Ioi t, ∀ r : ℝ, r<g y/W y + g z/W z →
      ∀ᶠ j in atTop, r≤e j y/W y + e j z/W z) : ∀ᵐ p ∂halves t, ∀ a : ℝ, a<pair W g p →
    ∀ᶠ j in atTop, a≤pair W (e j) p := by
  filter_upwards [halves_mem t] with p h₀
  have hy := hw p.1 h₀.1.1
  have hz := hw p.2 (ht.trans h₀.2)
  have he (f : ℝ → ℝ) :
      (f p.1/W p.1 + f p.2/W p.2)*(W p.1*W p.2) = pair W f p := by
    unfold pair
    field_simp
    exact mul_comm _ _
  intro a ha
  have h' := (div_lt_iff₀ (mul_pos hy hz)).mpr (ha.trans_eq (he g).symm)
  filter_upwards [h p.1 h₀.1 p.2 h₀.2 _ h'] with j hj
  exact ((div_le_iff₀ (mul_pos hy hz)).mp hj).trans_eq (he _)
/-- Exact integration of two-point lower bounds. Only pairs on opposite
    sides of the cut are tested, and no rate of convergence is needed. -/
theorem cross (ht : 0<t) (hM : 0<M) (hW : IntegrableOn W (Ioi 0))
    (hw : ∀ y : ℝ, 0<y → 0<W y)
    (hL : (∫ y in Ioc 0 t, W y) = M) (hR : (∫ z in Ioi t, W z) = M)
    (hi : ∀ᶠ j in atTop, IntegrableOn (e j) (Ioi 0))
    (hp : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤e j y)
    (hg : IntegrableOn g (Ioi 0))
    (h : ∀ y∈Ioc 0 t, ∀ z∈Ioi t, ∀ r : ℝ, r<g y/W y + g z/W z →
      ∀ᶠ j in atTop, r≤e j y/W y + e j z/W z) :
    ∀ r : ℝ, r<(∫ y in Ioi 0, g y) → ∀ᶠ j in atTop, r≤∫ y in Ioi 0, e j y := by
  have hn := cross_pointwise ht hw h
  obtain ⟨hg',he⟩ := pair_int ht hW hL hR hg
  have hu := fatou (hi.mono fun _ hj => (pair_int ht hW hL hR hj).1)
    (hp.mono fun _ hj => pair_nn ht hw hj) hg' hn
  rw [he] at hu
  intro r hr
  filter_upwards [hi,hu _ (mul_lt_mul_of_pos_left hr hM)] with j hj hj'
  rw [(pair_int ht hW hL hR hj).2] at hj'
  exact le_of_mul_le_mul_left hj' hM

end Planar.XT
