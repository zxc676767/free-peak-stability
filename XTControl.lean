import XTEstimate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.XT
open Ref

variable {W f g : ℝ → ℝ} {ε t : ℝ}

private theorem aggregate {a b u v R A B r : ℝ} (hA : 0<A) (hB : 0<B)
    (h₁ : (a-r*u)*B≤R) (h₂ : (b-r*v)*A≤R) : a+b≤r*(u+v)+R/B+R/A := by
  linarith only [(le_div_iff₀ hB).mpr h₁,(le_div_iff₀ hA).mpr h₂]

private theorem paired {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (hε : 0<ε)
    (hw : Integrable W μ) (hw' : Integrable W ν) (hf : Integrable f μ)
    (hf' : Integrable f ν) (hg : Integrable g μ) (hg' : Integrable g ν)
    (hW : ∀ᵐ y ∂μ, 0≤W y) (hW' : ∀ᵐ z ∂ν, 0≤W z)
    (hF : ∀ᵐ y ∂μ, 0≤f y) (hF' : ∀ᵐ z ∂ν, 0≤f z)
    (hA : 0<(∫ y, test W g ε y ∂μ)) (hB : 0<(∫ y, test W g ε y ∂ν)) :
    (∫ y, surplus f g y ∂μ)+(∫ y, surplus f g y ∂ν) ≤
      ε*((∫ y, W y ∂μ)+(∫ y, W y ∂ν)) +
      (∫ p, residual W f g p ∂μ.prod ν)/(∫ y, test W g ε y ∂ν) +
      (∫ p, residual W f g p ∂μ.prod ν)/(∫ y, test W g ε y ∂μ) :=
  aggregate hA hB (test_integral hε hw hw' hf hf' hg hg' hW hW' hF')
    ((test_integral hε hw' hw hf' hf hg' hg hW' hW hF).trans_eq (residual_symm _ _ _))

private theorem replaceTotals {a b c d e f : ℝ} (ha : a=b) (hc : c=d)
    (he : b≤ε*d+e+f) : a≤ε*c+e+f := by
  rw [ha,hc]
  exact he

/-- A quantitative bound on the excess of an individual loss. The two
    positive test masses exclude opposite constant shifts on the halves. -/
theorem control (ht : 0<t) (hε : 0<ε)
    (hw : IntegrableOn W (Ioi 0)) (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hW : ∀ y : ℝ, 0<y → 0<W y)
    (hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0≤f y)
    (hA : 0<(∫ y in Ioc 0 t, test W g ε y)) (hB : 0<(∫ y in Ioi t, test W g ε y)) :
    (∫ y in Ioi 0, surplus f g y) ≤ ε*(∫ y in Ioi 0, W y) +
      (∫ p, residual W f g p ∂halves t)/(∫ y in Ioi t, test W g ε y) +
      (∫ p, residual W f g p ∂halves t)/(∫ y in Ioc 0 t, test W g ε y) := by
  have hl := Ioc_subset_Ioi_self (a:=(0:ℝ)) (b:=t)
  have hr := Ioi_subset_Ioi ht.le
  have hw₁ : ∀ᵐ y ∂volume.restrict (Ioc 0 t), 0≤W y :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun _ hy => (hW _ hy.1).le
  have hw₂ : ∀ᵐ y ∂volume.restrict (Ioi t), 0≤W y :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun _ hy => (hW _ (ht.trans hy)).le
  have hq : IntegrableOn (surplus f g) (Ioi 0) := surplus_int (μ:=volume.restrict (Ioi (0:ℝ))) hf hg
  have h' := paired (W:=W) (g:=g) (f:=f) (μ:=volume.restrict (Ioc 0 t)) (ν:=volume.restrict (Ioi t)) hε
    (hw.mono_set hl) (hw.mono_set hr) (hf.mono_set hl) (hf.mono_set hr)
    (hg.mono_set hl) (hg.mono_set hr) hw₁ hw₂
    (ae_restrict_of_ae_restrict_of_subset (μ:=volume) hl hp) (ae_restrict_of_ae_restrict_of_subset (μ:=volume) hr hp)
    hA hB
  exact replaceTotals (ε:=ε) (split ht hq) (split ht hw) h'

end Planar.XT
