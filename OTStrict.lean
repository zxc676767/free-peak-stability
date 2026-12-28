import OTBudget
import OPCoefficient

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology Classical
namespace Planar.OT
open Dimension JS Ref
variable {m : ℕ} {s u v E : ℝ}

theorem old_strict (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v) :
    (∫ y in Ioi (0:ℝ), OP.full m s u v y) < constant s u v := by
  obtain ⟨hi,he⟩ := sharp_integral hs h
  have hj := OP.full_integrable hs h
  have ht (y : ℝ) (hy : 0<y) (ho : y<u ∨ v<y) :
      OP.full m s u v y < sharpWeight m s u v y := by
    have hu : y≠u := by rcases ho with hl|hr <;> have := h.hi <;> linarith
    have hv : y≠v := by rcases ho with hl|hr <;> have := h.hi <;> linarith
    have hp := OP.conversion_pos (by omega : 0<m+2) hs hy hu hv
    rw [OP.full,sharp_as_rate m s u v hy]
    refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (OP.amplitude_pos hs h)) hp
    exact ho.elim (cap_left h hy) (cap_right h)
  have hn : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      0≤sharpWeight m s u v y-OP.full m s u v y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply sub_nonneg.mpr
    by_cases ho : y<u ∨ v<y
    · exact (ht y hy ho).le
    obtain ⟨hl,hr⟩ := not_or.mp ho
    have ho' : y∈Icc u v := ⟨le_of_not_gt hl,le_of_not_gt hr⟩
    rw [OP.full,sharp_as_rate m s u v hy,cap_inside ho']
  have hd : IntegrableOn (fun y => sharpWeight m s u v y-OP.full m s u v y) (Ioi 0) :=
    hi.sub hj
  have hp : 0<(∫ y in Ioi (0:ℝ), sharpWeight m s u v y-OP.full m s u v y) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hd).mpr
    exact ((Measure.measure_Ioo_pos volume).mpr h.lo).trans_le
      (measure_mono fun y hy => ⟨(sub_pos.mpr (ht y hy.1 (Or.inl hy.2))).ne',hy.1⟩)
  rw [integral_sub hi hj,he] at hp
  exact sub_pos.mp hp

theorem weaker (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hE : 0≤E) (he : constant s u v*E≤1) :
    (∫ y in Ioi (0:ℝ), OP.full m s u v y)*E < 1 := by
  rcases hE.eq_or_lt with hz|hp
  · rw [←hz,mul_zero]
    exact zero_lt_one
  exact (mul_lt_mul_of_pos_right (old_strict hs h) hp).trans_le he

end Planar.OT