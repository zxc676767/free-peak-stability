import BAQCritical

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

/-- Every positive sequential limit has a positive energy witness. -/
theorem Extracted.witness (h : Extracted m s a) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hg : Tendsto G atTop (near (m+2) s)) (hb : 0<b)
    (hr : Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop (𝓝 b)) :
    ∃ (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2)),
      x∈K ∧ PR.Solid K ∧ volume.real K=1 ∧ 0∈interior K ∧ Report s K F ∧
      0<relaxed K F ∧ a^2*relaxed K F≤1 ∧
      b ≤ a*IGM.peak s K F x/2 ∧ a*IGM.peak s K F x/2 ≤ IGH.model s K F x := by
  obtain ⟨p,K,F,x,hp,hx,hK,hv,hz,hR,he,hh⟩ := h G hg
  have hbound : b ≤ a*IGM.peak s K F x/2 := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    apply le_of_tendsto (hr.comp hp.tendsto_atTop)
    simpa only [add_sub_cancel] using hh _ (sub_pos.mpr ht)
  refine ⟨K,F,x,hx,hK,hv,hz,hR,?_,he,hbound,model_upper hs hR hv he x⟩
  refine lt_of_le_of_ne (relaxed_nonneg K F) ?_
  intro h₀
  rw [hR.2.1 h₀.symm x,mul_zero,zero_div] at hbound
  exact not_le_of_gt hb hbound

/-- The limsup itself admits a marked upper witness. -/
theorem Extracted.maximal (h : Extracted m s a) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2)),
      x∈K ∧ PR.Solid K ∧ volume.real K=1 ∧ 0∈interior K ∧ Report s K F ∧
      0<relaxed K F ∧ a^2*relaxed K F≤1 ∧
      upper m s ≤ a*IGM.peak s K F x/2 ∧ a*IGM.peak s K F x/2 ≤ IGH.model s K F x := by
  obtain ⟨_,hg,hr⟩ := critical hs
  exact h.witness hs hg ((range hs).1.trans_le (range hs).2) hr

theorem Extracted.envelope (h : Extracted m s a) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hM : ∀ c∈Ioo (-1:ℝ) 1, ICZ.priceStar (m+2) s c ≤ M) :
    upper m s ≤ IGH.lower m s * (M / YH.price (m+2) s 0) := by
  obtain ⟨K,F,x,_,_,_,_,hR,hE,_,h₁,h₂⟩ := h.maximal hs
  exact h₁.trans (h₂.trans (((hR.2.2 hE).2.2.2 M hM x).2))

theorem convergence (hs : 0<1+((m+2:ℕ):ℝ)*s) (he : upper m s ≤ IGH.lower m s) :
    Tendsto (fun ε => FP.modulus (m+2) s ε / Real.sqrt ε) (𝓝[>] (0:ℝ)) (𝓝 (IGH.lower m s)) := by
  obtain ⟨C,_,hc⟩ := LU.global_modulus (by omega) hs
  obtain ⟨B,_,hb⟩ := HI.sharp_lower (by omega) hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  have hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), B ≤ FP.modulus (m+2) s ε / Real.sqrt ε :=
    (hb.and eventually_mem_nhdsWithin).mono fun ε he =>
      (le_div_iff₀ (Real.sqrt_pos.mpr he.2)).mpr he.1
  exact tendsto_of_le_liminf_of_limsup_le le_rfl he (isBoundedUnder_of_eventually_le hu)
    (isBoundedUnder_of_eventually_ge hl)

/-- If there is a genuine gap, one marked body, with positive energy,
has a strict premium even after refitting. The mark can be an extreme point. -/
theorem Extracted.gap (h : Extracted m s a) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hu : lower m s < upper m s) :
    ∃ (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (x : Space (m+2)),
      x∈K.extremePoints ℝ ∧ PR.Solid K ∧ volume.real K=1 ∧ 0∈interior K ∧
      Report s K F ∧ 0<relaxed K F ∧ a^2*relaxed K F≤1 ∧
      0<IGH.base s K F ∧ IGH.base s K F≤lower m s ∧
      upper m s ≤ IGH.model s K F x ∧ ¬Clear s K F x := by
  obtain ⟨K,F,x,hx,hK,hv,hz,hR,hE,he,h₁,h₂⟩ := h.maximal hs
  obtain ⟨p,hp,hm⟩ := hR.1
  have h₃ := h₁.trans (h₂.trans (hm x hx))
  obtain ⟨hb,_,hc,_⟩ := hR.2.2 hE
  exact ⟨K,F,p,hp,hK,hv,hz,hR,hE,he,hb.1,hb.2,h₃,fun hh => not_le_of_gt hu (h₃.trans (hc _ hh))⟩

open YH ICZ

theorem Extracted.ratio (h : Extracted m s a) (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ z∈Ioo (-1:ℝ) 0, aStar (m+2) s z=YH.q (m+2) s ∧
      (∀ c∈Ioo (-1:ℝ) 1, priceStar (m+2) s c ≤ priceStar (m+2) s z) ∧
      1 ≤ upper m s / lower m s ∧
      upper m s / lower m s ≤ priceStar (m+2) s z / price (m+2) s 0 := by
  have hn : 1<m+2 := by omega
  obtain ⟨z,hz,he⟩ := a_mean (by omega) (reduced_pos hn hs)
  have hm : z ∈ Ioo (-1:ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
  have ht : aStar (m+2) s z=YH.q (m+2) s := by rw [aStar,he,mean_eq hn hs]
  have hM (c) (hc : c∈Ioo (-1:ℝ) 1) : priceStar (m+2) s c ≤ priceStar (m+2) s z := by
    simpa only [ht,sub_self,mul_zero,add_zero] using IDE.star_support hn hs hm hc
  have hp := (range hs).1
  exact ⟨z,hz,ht,hM,(one_le_div hp).mpr (range hs).2,(div_le_iff₀' hp).mpr (h.envelope hs hM)⟩

end Planar.BAQ
