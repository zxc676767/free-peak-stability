import IDEUniform
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IP
open Ref YH ICZ IDE
variable {n : ℕ} {s c d r h u v t b e P Q Z : ℝ}

variable {l L m w z : ℝ}

def Bounds (n : ℕ) (s l L : ℝ) :=
  0<l ∧ 0<L ∧ ∀ P Q Z : ℝ, 0≤P → 0≤Q → 0≤Z →
    ∃ c∈Ioo (-1:ℝ) 1, score n s P Q Z=payoff n s c P Q Z ∧
      l≤price n s c ∧ l≤price n s (-c) ∧ l≤priceStar n s (-c) ∧
      price n s (-c)≤L ∧ priceStar n s (-c)≤L

theorem bounds (hn : 1<n) (hs : 0<1+(n:ℝ)*s) : ∃ l L, Bounds n s l L := by
  obtain ⟨z,hz,hi,hb⟩ := window hn hs
  obtain ⟨L,hL,hu⟩ := star_cap hn hs
  have hne : (Icc z (-z)).Nonempty := ⟨0,hz.2.le,neg_nonneg.mpr hz.2.le⟩
  obtain ⟨a,ha,hl⟩ := isCompact_Icc.exists_isMinOn hne ((price_cont (by omega) hs).mono hi)
  refine ⟨_,L,price_pos (by omega) hs (hi ha),hL,?_⟩
  intro P Q Z hP hQ hZ
  obtain ⟨c,hc,he⟩ := hb P Q Z hP hQ hZ
  have hg : -c∈Icc z (-z) := ⟨by linarith only [hc.2],neg_le_neg hc.1⟩
  have hp := (premium hn hs (hi hg)).le
  exact ⟨c,hi hc,score_eq hn hs hP hQ hZ (hi hc) he,hl hc,hl hg,(hl hg).trans hp,
    hp.trans (hu _ (hi hg)), hu _ (hi hg)⟩

def spread (b : ℝ) (x : Fin n → ℝ) := |b| + ∑ i, |x i|

theorem locked {x : Fin n → ℝ} : spread b x=0 ↔ b=0 ∧ x=0 := by
  constructor
  · intro he
    unfold spread at he
    have hh := add_eq_zero_iff_of_nonneg (abs_nonneg b)
      (show 0≤∑ i, |x i| from Finset.sum_nonneg fun i _ => abs_nonneg _)
    obtain ⟨h₁,h₂⟩ := hh.mp he
    refine ⟨abs_eq_zero.mp h₁,funext fun i => abs_eq_zero.mp ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i))).mp h₂ i (Finset.mem_univ i)
  · rintro ⟨rfl,rfl⟩
    simp [spread]
end Planar.IP