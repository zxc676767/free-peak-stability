import IGHReport
import NCResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

/-- The upper coefficient for the unrestricted modulus. -/
def upper (m : ℕ) (s : ℝ) :=
  limsup (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ))

/-- Output of the all-height comparison on each sequence of inputs. -/
def Extracted (m : ℕ) (s a : ℝ) : Prop :=
  ∀ G : ℕ → Space (m+2) → ℝ, Tendsto G atTop (near (m+2) s) →
    ∃ (p : ℕ → ℕ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2)),
      StrictMono p ∧ x∈K ∧ PR.Solid K ∧ volume.real K=1 ∧ 0∈interior K ∧
      IGH.Report s K F ∧ a^2 * OR.relaxed K F ≤ 1 ∧
      ∀ ε>0, ∀ᶠ j in atTop, FP.dist s (G (p j))/Real.sqrt (V.errorV s (G (p j))) ≤
        a * IGM.peak s K F x/2+ε

theorem relaxed_nonneg (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) :
    0≤relaxed K F := by
  refine Real.sSup_nonneg' ⟨0,?_,le_rfl⟩
  intro c hc
  refine ⟨1,zero_lt_one,?_⟩
  intro Y Z W hy hz hw _ _ _
  exact hc.le.trans (OQ.positive hy hz hw)

/-- The comparison never exceeds the marked normalized coefficient.
At zero energy the peak price vanishes identically. -/
theorem model_upper (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (h : Report s K F) (hv : volume.real K=1) (he : a^2*relaxed K F≤1)
    (x : Space (m+2)) :
    a * IGM.peak s K F x/2 ≤ model s K F x := by
  rcases (relaxed_nonneg K F).eq_or_lt with h₀|h₀
  · simp [IGH.model,h.2.1 h₀.symm]
  obtain ⟨M,_,hM⟩ := IDE.star_cap (by omega) hs
  obtain ⟨hb,_,_,hm⟩ := h.2.2 h₀
  have hi := hb.1.trans_le (hm M hM x).1
  have hr : a*Real.sqrt (relaxed K F) ≤ 1 := by
    have hh : (a*Real.sqrt (relaxed K F))^2 ≤ 1 := by
      rw [mul_pow,Real.sq_sqrt h₀.le]
      exact he
    nlinarith only [hh,sq_nonneg (a*Real.sqrt (relaxed K F)-1)]
  refine le_trans ?_ (mul_le_of_le_one_left hi.le hr)
  unfold IGH.model
  rw [hv,mul_one]
  have ht := Real.sqrt_pos.mpr h₀
  apply le_of_eq
  field_simp
  ring

theorem pointwise (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (h : Report s K F) (hv : volume.real K=1) (he : a^2*relaxed K F≤1)
    (x : Space (m+2))
    (hh : ∀ ε>0, ∀ᶠ j in atTop, FP.dist s (G j)/Real.sqrt (V.errorV s (G j)) ≤
      a * IGM.peak s K F x/2+ε) :
    limsup (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop ≤ model s K F x := by
  have hn : ∀ᶠ j in atTop, 0≤FP.dist s (G j)/Real.sqrt (V.errorV s (G j)) :=
    Eventually.of_forall fun j => div_nonneg (Real.sInf_nonneg (by
      rintro _ ⟨q,_,_,rfl⟩
      exact FP.tv_nonneg _ _)) (Real.sqrt_nonneg _)
  refine le_trans ?_ (model_upper hs h hv he x)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hn)
  simpa only [add_sub_cancel] using hh _ (sub_pos.mpr hb)


theorem range (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    0<lower m s ∧ lower m s ≤ upper m s := by
  obtain ⟨C,_,hc⟩ := LU.global_modulus (by omega) hs
  obtain ⟨B,hB,hb⟩ := HI.sharp_lower (by omega) hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  have hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), B ≤ FP.modulus (m+2) s ε / Real.sqrt ε :=
    (hb.and eventually_mem_nhdsWithin).mono fun ε he =>
      (le_div_iff₀ (Real.sqrt_pos.mpr he.2)).mpr he.1
  exact ⟨hB.trans_le (le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge hl),
    liminf_le_limsup (isBoundedUnder_of_eventually_le hu) (isBoundedUnder_of_eventually_ge hl)⟩

end Planar.BAQ
