import JYCdf

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace Planar.JY
open Ref CX ND Dimension BP
variable {n : ℕ} {s a b t x y z u : ℝ} {f : Space n → ℝ} {R : ℝ → ℝ}

/-- The radial cost agrees with T_s(log(M/f)) on the positive set.
Its extension elsewhere has zero sampling mass. -/
def cost (s : ℝ) (f : Space n → ℝ) := T s ∘ information f

theorem cost_meas (hf : Law s f) : Measurable (cost s f) :=
  (T_continuous s).measurable.comp (info_meas hf)

theorem radial_support (n : ℕ) (s : ℝ) (R : ℝ → ℝ) :
    T s ∘ BP.time s =ᵐ[radialMeasure n s R] id := by
  rw [radialMeasure,EventuallyEq,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    have he : BP.time s 0 = 0 := by simpa only [T_zero] using time_T s 0
    simp [he,T_zero]
  have hm : ae (continuousPart n s R) ≤ ae (U_law n s) :=
    Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
  exact ((TL.U_mem n s).mono (fun _ ht => T_time ht)).filter_mono hm

/-- The decreasing likelihood ratio formula as a measure identity, retaining the possible atom at zero. -/
theorem likelihood (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (sampling f).map (cost s f) =
      ENNReal.ofReal (radius s f 0 ^ n) • Measure.dirac 0 +
      (U_law n s).withDensity (fun t => ENNReal.ofReal (ell n s (radius s f) t)) := by
  rw [cost,← Measure.map_map (T_continuous s).measurable (info_meas hf),
    ← radial_time hf hn hs,Measure.map_map (T_continuous s).measurable (time_meas s),
    Measure.map_congr (radial_support n s (radius s f)),Measure.map_id]
  rfl

theorem peak_atom (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    (sampling f).map (cost s f) {0} = ENNReal.ofReal (radius s f 0 ^ n) := by
  have h : U_law n s {0} = 0 := by
    rw [U_law]
    simp
  rw [likelihood hf hn hs,Measure.add_apply,Measure.smul_apply,
    withDensity_absolutelyContinuous _ _ h,Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp

end Planar.JY
