import BAVBudget
import IGHModel
import HBInvert

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Planar.BCG
open Dimension BAV
variable {m : ℕ} {s B : ℝ} {K P : Set (Space (m+2))} {x : Space (m+2)}

/-- Exact inversion of the variance deficit transfers a lower bound at a
fixed marked point to the unrestricted lower limit for all small budgets. -/
theorem recover_at (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hx : x∈K) (hp : PR.Solid P) (hE : 0<OQ.Q K K P)
    (h : ∀ f, Realizes s K P x f → ∀ c : ℝ, c<B →
      ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f d)) :
    B / Real.sqrt (OQ.Q K K P) ≤ IGH.lower m s := by
  obtain ⟨f,hf,ht⟩ := marked_laws hs hk hp hx
  obtain ⟨d,hd,he,hr⟩ := invert hE (continuous_error hs hk hp hf) ht
  obtain ⟨C,_,hc⟩ := LU.global_modulus (by omega) hs
  have hu : ∀ᶠ b in 𝓝[>] (0:ℝ), FP.modulus (m+2) s b / Real.sqrt b ≤ C :=
    eventually_mem_nhdsWithin.mono fun b hb =>
      (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr (hc _ (show 0<b from hb).le)
  by_contra! hbad
  obtain ⟨a,ha,ha'⟩ := exists_between hbad
  obtain ⟨c,hc₀,hc'⟩ := exists_between ((lt_div_iff₀ (Real.sqrt_pos.mpr hE)).mp ha')
  have hr' := hr.const_mul c
  rw [←mul_div_assoc,mul_one] at hr'
  have ha₀ := (lt_div_iff₀ (Real.sqrt_pos.mpr hE)).mpr hc₀
  apply not_le.mpr ha
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge ?_
  filter_upwards [hr'.eventually_const_lt ha₀,hd.eventually (h f hf c hc'),he,
    hd.eventually eventually_mem_nhdsWithin] with b hb hb' he' hp'
  have hm := HB.modulus_le (by omega) hs (hf _ hp').1 he'.le
  rw [←mul_div_assoc] at hb
  exact hb.le.trans (div_le_div_of_nonneg_right (hb'.trans hm) (Real.sqrt_nonneg _))

theorem recover (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : 0∈K) (hp : PR.Solid P) (hE : 0<OQ.Q K K P)
    (h : ∀ f, Realizes s K P 0 f → ∀ c : ℝ, c<B →
      ∀ᶠ d in 𝓝[>] (0:ℝ), c*d ≤ FP.dist s (f d)) :
    B / Real.sqrt (OQ.Q K K P) ≤ IGH.lower m s :=
  recover_at hs hk hz hp hE h

end Planar.BCG

