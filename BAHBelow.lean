import BAHChart

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAH
open Dimension ND Ref JS NA
variable {n : ℕ} {s u v y B C t : ℝ} {f g : Space n → ℝ}
  {F G : ℕ → Space n → ℝ} {τ : ℕ → ℝ} {L : ℝ → ℝ} {j : ℕ}

variable {e : Space n ≃L[ℝ] Space n} {o w z x : Space n} {D : Set (Space n)} {a : ℝ}

theorem zero_peak (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hg : Law s g)
    (hm : BL.mean g=Center.mu n s) : volume.real (level g 0) = 0 := by
  obtain ⟨w,hw⟩ := hg.attained
  have h := BL.linear_model hg (hg.linear_of_mean hn hs hm hw)
  obtain ⟨z,K,hK,_,he⟩ := PR.Model.peak hg (T_continuous s) (T_strict s).monotone
    (T_zero s).ge h
  have hh : level g 0 = {z} := by
    rw [he 0 (mem_Ici.mpr le_rfl)]
    simp [T_zero,hK.nonempty]
  letI : NeZero n := ⟨hn.ne'⟩
  letI : Nontrivial (Space n) := by unfold Space; infer_instance
  simp [hh,Measure.real]

/-- At the moving cutoff the comparison level may contain a point. -/
theorem below_fit (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : Fit s f g t) (ht : y≤ -t) :
    HI.gap (M f) f g y = volume.real (level f y)*(M f*Real.exp (-y)) := by
  have hm : M g ≤ M f * Real.exp (-y) := by
    rw [hg.2.2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) hf.M_eq.1.le
  have hsub : HI.slice g (M f) y ⊆ level g 0 := by
    intro x hx
    simpa only [level,mem_setOf_eq,neg_zero,Real.exp_zero,mul_one] using (hm.trans hx)
  have hz := (measureReal_mono hsub (μ:=volume) (hg.1.level_compact 0).measure_lt_top.ne).trans_eq
    (zero_peak hn hs hg.1 hg.2.1)
  have h₁ := hf.level_compact y
  have h₂ : IsCompact (HI.slice g (M f) y) :=
    hg.1.compact_ge (mul_pos hf.M_eq.1 (Real.exp_pos _))
  have h₃ := HG.delta_triangle h₁ h₂ isCompact_empty
  have h₄ := HG.delta_triangle h₁ isCompact_empty h₂
  rw [HG.delta_empty,HG.delta_empty] at h₃
  rw [HG.delta_empty,HG.delta_symm ∅,HG.delta_empty] at h₄
  rw [HI.gap_slice hf.M_eq.1 hf hg.1]
  change HG.delta (level f y) (HI.slice g (M f) y) * _ = _
  congr 1
  linarith only [hz,h₃,h₄]

theorem below (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hf : Law s f)
    (hg : BAQ.Matches s u v f g e o w z D a x) (ht : y≤ -BAQ.shift s u v f D) :
    HI.gap (M f) f g y = volume.real (level f y)*(M f*Real.exp (-y)) :=
  below_fit hn hs hf (fit_of_matches hg) ht

end Planar.BAH