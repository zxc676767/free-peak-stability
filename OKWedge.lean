import OKStrict

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {A D : Set E} {f g : ℝ → ℝ}

theorem fiber_bound (hm : MeasurableSet D) (hd : volume D ≠ ∞)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x∈D, x 1 ∈ Icc 0 t ∧ x 0 ∈ Icc (f (x 1)) (g (x 1))) :
    volume.real D ≤ ∫ p in Ioc 0 t, max (g p-f p) 0 := by
  let R := splitE '' D
  have hR : MeasurableSet R := splitE.measurableSet_image.mpr hm
  have hfin : volume R ≠ ∞ := by
    rw [← split_mp.measure_preimage hR.nullMeasurableSet]
    simpa [R,preimage_image_eq _ splitE.injective] using hd
  let F := R.indicator (1 : ℝ × ℝ → ℝ)
  have hi : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff hR).mpr (integrableOn_const.mpr (Or.inr hfin.lt_top))
  have he : volume.real D = volume.real R := by
    rw [← split_mp.measureReal_preimage hR.nullMeasurableSet]
    simp [R,preimage_image_eq _ splitE.injective]
  rw [he,← integral_indicator_one hR,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  change (∫ p, F p ∂volume.prod volume) ≤ _
  rw [integral_prod_symm _ hi]
  refine integral_mono_ae hi.integral_prod_right
    (((hg.sub hf).max continuous_const).integrableOn_Icc.integrable_indicator measurableSet_Icc) ?_
  filter_upwards [hi.prod_left_ae] with p hp
  have hx (q : ℝ) (hy : (q,p)∈R) : p∈Icc 0 t ∧ q∈Icc (f p) (g p) := by
    obtain ⟨x,hx,he⟩ := hy
    rw [split_apply,Prod.mk.injEq] at he
    simpa only [he.1,he.2] using h x hx
  by_cases ht : p∈Icc 0 t
  · rw [indicator_of_mem ht]
    rw [← Real.volume_real_Icc,← integral_indicator_one measurableSet_Icc]
    refine integral_mono hp ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))) ?_
    intro q
    by_cases hy : (q,p)∈R
    · simp [F,hy,(hx q hy).2]
    simp [F,hy,indicator]
    split <;> simp
  have hy (q : ℝ) : (q,p)∉R := fun hm => ht (hx q hm).1
  simp [F,hy,ht]

end Planar.OK
