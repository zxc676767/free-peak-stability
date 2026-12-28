import ZVExact
import ZTAligned
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ZV
open Ref PC
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


variable {S V A : ℕ → Set (Space (m+2))} {δ : ℕ → ℝ}

/-- The exact coefficient is attained along a recovery diagonal with arbitrary step caps. -/
theorem realize (h : OP.Aligned Y S V A δ F) (hi : PC.Nonaffine Y F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hd : ∀ j, d j∈Ioo (0:ℝ) 1) (hd' : Tendsto d atTop (𝓝 0))
    {L : ℕ → ℝ} (hL : ∀ j, 0<L j)
    (hb : (∃ x, QC.best Y F=QC.cost Y F 0 x) ∨
      ((∀ y∈Y, -y∈Y) ∧ ∀ᵐ ω ∂σ (m+2), F (-ω) = -F ω)) :
    let E := relaxed Y F
    let c := (QC.best Y F / volume.real Y * XV.rate (m+2) s)/Real.sqrt E
    0<c ∧ c≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) ∧
    ∃ (R : ℕ → Trial m) (l : ℕ → ℝ) (G g : ℕ → Space (m+2) → ℝ),
      Recovery Y 0 2 F E d R ∧ (∀ j, l j∈Ioo (0:ℝ) (L j)) ∧ Tendsto l atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
        OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B)) ∧
      Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E) ∧
      Tendsto (fun j => Planar.V.errorV s (G j)) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop (𝓝 c) ∧
      (∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s) ∧
      Tendsto (fun j => ∫ y, |XU.density (G j) (g j) (l j*d j) y -
        XT.profile (m+2) s (QC.best Y F) y|) atTop (𝓝 0) := by
  intro E c
  obtain ⟨hc,hc'⟩ := XV.modulus_lower h hs hi
  have hE : 0<E := (PC.energy_iff h).mpr hi
  obtain ⟨R,l,G,hr,hl,hl',hG,he⟩ := OU.realize_diagonal h hd hd' hs
    (L:=fun j => min (L j) (d j)) (fun j => lt_min (hL j) (hd j).1)
  have hp (j) := (hd j).1
  have hq (j) := (hl j).1
  have hm := little hp hd' (l:=l) (fun j => ⟨hq j,((hl j).2.trans_le (min_le_right _ _))⟩) m
  have hb' : ∃ x, QC.best Y F=QC.cost Y F 0 x := by
    rcases hb with a|⟨a,b⟩
    · exact a
    exact (ZT.symmetry h.body h.center h.square hr hp hd' a b).2
  obtain ⟨x,hx⟩ := hb'
  obtain ⟨hD,g,hg,hg'⟩ := matched h.body h.center h.square hr hp hd' hq hl' hs hG hm
    (ZT.aligned_mean h) hx
  refine ⟨hc,hc',R,l,G,g,hr,fun j => ⟨hq j,(hl j).2.trans_le (min_le_left _ _)⟩,
    hl',hG,he,?_,normalized hp hq hE he hD,hg,hg'⟩
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := he.mul ((hl'.mul hd').pow 2)
    rw [zero_mul,zero_pow (by decide : 2≠0),mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    exact div_mul_cancel₀ _ (pow_pos (mul_pos (hq j) (hp j)) _).ne'
  filter_upwards [he.eventually_const_lt hE] with j hj
  exact lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))

end Planar.ZV
