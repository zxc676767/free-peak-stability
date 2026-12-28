import NCSandwich
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NC
open Dimension ND Ref JS NA NL
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}

def normalized (H : ℝ → ℝ) (ε : ℝ) := H ε / Real.sqrt ε

theorem scale_right (ha : 0<a) :
    Tendsto (fun ε : ℝ => a*ε) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul a
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos ha hx

structure Comparison (F G : ℝ → ℝ) : Prop where
  lower : ∀ᶠ ε in 𝓝[>] (0:ℝ), G ε ≤ F ε
  upper : ∀ η>0, ∃ a>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε ≤ G (a*ε)+η

theorem normalized_compare (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Roots n s u v) :
    Comparison (normalized (FP.modulus n s)) (normalized (two n s u v)) := by
  obtain ⟨C,hC,hb⟩ := sandwich hn hs h
  obtain ⟨K,hK,hk⟩ := LU.global_modulus hn hs
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_le_div_of_nonneg_right (admissible hn hs h (show 0<ε from hε).le).2.1
      (Real.sqrt_nonneg _)
  intro η hη
  let δ := η/2/K
  have hδ : 0<δ := by unfold δ; positivity
  have hr : δ*K=η/2 := div_mul_cancel₀ _ hK.ne'
  have ht := (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).sqrt.const_mul C
  rw [Real.sqrt_zero,mul_zero] at ht
  refine ⟨1+δ,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb δ hδ,
    mem_nhdsWithin_of_mem_nhds (ht.eventually (eventually_lt_nhds (half_pos hη)))] with ε hε he ht'

  have hp : 0<ε := hε
  have ha : 0<(1+δ)*ε := by positivity
  have hd := admissible hn hs h ha.le
  let y := normalized (two n s u v) ((1+δ)*ε)
  have hy : 0 ≤ y := div_nonneg hd.1 (Real.sqrt_nonneg _)
  have hy' : y ≤ K := (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mpr
    (hd.2.1.trans (hk _ ha.le))
  have eq : two n s u v ((1+δ)*ε) = y * (Real.sqrt (1+δ)*Real.sqrt ε) := by
    rw [←Real.sqrt_mul (by positivity : 0≤1+δ)]
    exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr ha).ne').symm
  have hu : Real.sqrt (1+δ) ≤ 1+δ := (Real.sqrt_le_iff).mpr
    ⟨by positivity,by nlinarith⟩
  have hc : y*Real.sqrt (1+δ) + C*Real.sqrt ε ≤ y+η := by
    change C*Real.sqrt ε < η/2 at ht'
    linarith only [mul_le_mul_of_nonneg_left hu hy,
      mul_le_mul_of_nonneg_left hy' hδ.le,hr,ht']
  change FP.modulus n s ε / Real.sqrt ε ≤ y+η
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
  refine he.2.trans ?_
  rw [eq]
  have hf := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg ε)
  rw [add_mul,mul_assoc C,Real.mul_self_sqrt hp.le] at hf
  linarith only [hf]
end Planar.NC
