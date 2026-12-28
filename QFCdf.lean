import QBase

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Planar.QC
open ND Dimension
variable {n : ℕ} {f : Space n → ℝ}

theorem Phi_lt (t : ℝ) : Phi t < 1 := by
  have hp : 0 < ∫ y in Ioi t, TG.G y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (TG.G_pos y).le) TG.G_int.integrableOn).mpr
    exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a:=t))).trans_le
      (measure_mono fun y hy => ⟨(TG.G_pos y).ne',hy⟩)
  rw [Phi,div_lt_iff₀ TG.K_pos,one_mul]
  exact sub_pos.mp (by rwa [TG.H_tail])

theorem Phi_bounds (t : ℝ) : 0 ≤ Phi t ∧ Phi t ≤ 1 :=
  ⟨div_nonneg (integral_nonneg (fun y => (TG.G_pos y).le)) TG.K_pos.le,(Phi_lt t).le⟩

theorem cdf_bounds (hf : Law 0 f) (t : ℝ) : 0 ≤ cdf f t ∧ cdf f t ≤ 1 := by
  letI := hf.sampling_prob
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem kol_le (_hf : Law 0 f) {b : ℝ} (h : ∀ t, |cdf f t - Phi t| ≤ b) : kol f ≤ b :=
  ciSup_le h

theorem kol_ge (hf : Law 0 f) (t : ℝ) : |cdf f t - Phi t| ≤ kol f := by
  unfold kol
  refine le_ciSup (f := fun x : ℝ => |cdf f x - Phi x|) ?_ t
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨h₁,h₂⟩ := Phi_bounds x
  obtain ⟨h₃,h₄⟩ := cdf_bounds hf x
  rw [abs_le]
  constructor <;> linarith

end Planar.QC
