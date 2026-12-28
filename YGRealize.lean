import YGResult

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- Realize the relaxed joint coefficient on a step sequence fixed in
advance, with arbitrary additional ceilings on the cap scales. -/
theorem realize (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) (hdist : Matches s K F (relaxed K F))
    (hd : ∀ j, d j∈Ioo (0:ℝ) 1) (hd' : Tendsto d atTop (𝓝 0))
    {cap : ℕ → ℝ} (hcap : ∀ j, 0<cap j) :
    let E := relaxed K F
    let C := (YJ.joint s K F/(2*volume.real K))/Real.sqrt E
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) ∧
    ∃ (R : ℕ → Trial m) (l : ℕ → ℝ) (G : ℕ → Space (m+2) → ℝ),
      Recovery K 0 2 F E d R ∧
      (∀ j, l j∈Ioo (0:ℝ) (cap j)) ∧ Tendsto l atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0,
        level (G j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
          l j • ((2:ℝ) • (R j).B)) ∧
      Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E) ∧
      Tendsto (fun j => V.errorV s (G j)) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop (𝓝 (YJ.joint s K F/(2*volume.real K))) ∧
      Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop (𝓝 C) := by
  obtain ⟨hc,hc'⟩ := modulus_lower h hs hi hdist
  have hE := (PC.energy_iff h).mpr hi
  obtain ⟨R,l,G,hr,hl,hl',hg,he⟩ := OU.realize_diagonal h hd hd' hs hcap
  have hp := fun j => (hd j).1
  have hq := fun j => (hl j).1
  have hD := hdist hr hp hd' hq hl' hg he
  refine ⟨hc,hc',R,l,G,hr,hl,hl',hg,he,?_,hD,normalized hp hq hE he hD⟩
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := he.mul ((hl'.mul hd').pow 2)
    rw [zero_mul,zero_pow (by decide : 2≠0),mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    exact div_mul_cancel₀ _ (pow_pos (mul_pos (hq j) (hp j)) _).ne'
  filter_upwards [he.eventually_const_lt hE] with j hj
  exact lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))

end Planar.YG
