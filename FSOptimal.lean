import FSMod

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.FS
open BP Ref ND Dimension
variable {s m a b ε p B : ℝ}

theorem no_little_o (hs : 0 < 1+s) (hm : 0 < m)
    {g : ℝ → ℝ} (hg : Tendsto (fun t => g t / t) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space 1 → ℝ, Law s f ∧ M f = m ∧
      V.errorV s f = ε ∧ g ε < FP.dist s f := by
  obtain ⟨b,hb,hb'⟩ := exists_between (half_pos hs)
  filter_upwards [self_mem_nhdsWithin,hg.eventually (gt_mem_nhds hb),
    witness hs hm hb'] with t ht h₁ h₂
  obtain ⟨f,hf,hM,he,hl⟩ := h₂
  exact ⟨f,hf,hM,he,(div_lt_div_iff_of_pos_right (show 0<t from ht)).mp (h₁.trans hl)⟩

theorem optimal_power (hs : 0 < 1+s) (hm : 0 < m) (hp : 1 < p) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ f : Space 1 → ℝ, Law s f ∧ M f = m ∧
      V.errorV s f = ε ∧ C * ε^p < FP.dist s f := by
  apply no_little_o hs hm (g:=fun t => C * t^p)
  have ht := ((Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.mpr hp).le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul C
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_sub_one (show 0 < t from ht).ne',mul_div_assoc]

theorem modulus_not_O (hs : 0 < 1+s) {P : ℝ → Prop} (hP : ∃ m, 0 < m ∧ P m) (hp : 1 < p) :
    ¬ (fun ε => modulus s ε P) =O[𝓝[>] (0:ℝ)] (fun ε => ε ^ p) := by
  intro ho
  obtain ⟨C,_,hC⟩ := isBigO_iff'.mp ho
  obtain ⟨m,hm,hPm⟩ := hP
  have hb := V.bounded one_pos (one hs) (V.flat_limit one_pos (one hs))
    (V.comparison_all one_pos (one hs)) (lt_add_one _) P
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he,hu,f,hf,hM,hd,hv⟩ :=
    (h₀.and (hC.and (hb.and (optimal_power hs hm hp C)))).exists
  have hmf : P (M f) := hM.symm ▸ hPm
  have h₁ : FP.dist s f ≤ modulus s ε P := by
    refine le_csSup ⟨(V.constant 1 s+1)*V.root 1 ε,?_⟩ ⟨f,hf,hmf,hd.le,rfl⟩
    rintro _ ⟨g,hg,hP',hd',rfl⟩
    exact (FP.bounds hg one_pos (one hs)).2.trans (hu _ ⟨g,hg,hP',hd',rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_pos_of_pos hε p).le] at he
  exact (not_le.mpr hv) (h₁.trans ((le_abs_self _).trans he))

end Planar.FS

