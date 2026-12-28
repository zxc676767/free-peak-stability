import BBXResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


abbrev plain (s ε η c β : ℝ) (x : Space n) :=
  totalCost s ε η c β x (price n s c)

/-- All upper bounds for the dual tests, with arbitrary drift parameters. -/
def levels (n : ℕ) (f : ℝ → ℝ → Space n → ℝ) :=
  {C : ℝ | ∃ (β : ℝ) (x : Space n), ∀ c∈Ioo (-1:ℝ) 1, f c β x ≤ C}

def Opt (n : ℕ) (f : ℝ → ℝ → Space n → ℝ) (ε C : ℝ) :=
  IsLeast (levels n f) C ∧
    ∀ (β : ℝ) (x : Space n),
      (∀ c∈Ioo (-1:ℝ) 1, f c β x ≤ C) ↔ β=1 ∧ x=mark n ε

theorem opt {f : ℝ → ℝ → Space n → ℝ}
    (hc : c∈Ioo (-1:ℝ) 1)
    (hl : ∀ β x, C ≤ f c β x ∧ (f c β x = C ↔ β=1 ∧ x=mark n ε))
    (hu : ∀ d∈Ioo (-1:ℝ) 1, f d 1 (mark n ε) ≤ C) : Opt n f ε C := by
  refine ⟨⟨⟨1,mark n ε,hu⟩,?_⟩,?_⟩
  · rintro D ⟨β,x,h⟩
    exact (hl β x).1.trans (h c hc)
  intro β x
  constructor
  · intro h
    exact (hl β x).2.mp (le_antisymm (h c hc) (hl β x).1)
  rintro ⟨rfl,rfl⟩
  exact hu

theorem canonical_upper (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hε : 0<ε) (he : ε<η) (hc : c∈Ioo (-1:ℝ) 1) :
    bill s ε η c 1 (mark n ε) ≤ marked n s ε η ∧
    plain s ε η c 1 (mark n ε) ≤ unmarked n s ε η := by
  have hk := mul_pos (area_pos n hε) (sub_pos.mpr he)
  have ht : 0≤2*area n ε*(η-ε) := by linarith only [hk]
  change totalCost s ε η c 1 (mark n ε) (priceStar n s c) ≤ _ ∧
    totalCost s ε η c 1 (mark n ε) (price n s c) ≤ _
  rw [canonical he,canonical he,marked,unmarked]
  constructor
  · refine le_trans (le_of_eq ?_) (IDE.le_score hn hs le_rfl hk.le hk.le (YJ.flip hc))
    rw [IDE.payoff,neg_neg];ring
  refine le_trans (le_of_eq ?_) (IDE.le_score hn hs le_rfl ht le_rfl (YJ.flip hc))
  rw [IDE.payoff,neg_neg];ring

theorem plain_test (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ c∈Ioo (-1:ℝ) 1, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      Winner s ε η c (price n s c) (unmarked n s ε η) n := by
  obtain ⟨l,L,hb⟩ := IP.bounds hn hs
  obtain ⟨d,hd,hscore,h₁,h₂,_,h₄,_⟩ := hb.2.2 0 2 0 le_rfl (by norm_num) le_rfl
  refine ⟨-d,YJ.flip hd,?_⟩
  filter_upwards [small hn hb.1 L] with ε h
  intro η he
  have hl : unmarked n s ε η =
      area n ε*(η-ε)*price n s (-d)+area n ε*(η-ε)*price n s (-d) := by
    rw [(scales hn hs h.1.1 he).2,hscore,IDE.payoff];ring
  refine pair_unique he h.2.2 hl ?_
  intro β x
  rw [hl]
  exact linear_bound hn h.1 h.2.1 hb.1 (by simpa only [neg_neg] using h₁) h₂ h₂ h₄ h₄ η β x

/-- Both finite minimax problems attain their exact values only at unit
scale and the marked point. Their strict difference survives optimization. -/
theorem minima (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      Opt n (bill s ε η) ε (marked n s ε η) ∧
      Opt n (plain s ε η) ε (unmarked n s ε η) ∧
      sInf (levels n (plain s ε η)) < sInf (levels n (bill s ε η)) := by
  obtain ⟨d,hd,hm⟩ := test hn hs
  obtain ⟨c,hc,hu⟩ := plain_test hn hs
  filter_upwards [eventually_mem_nhdsWithin,hm,hu] with ε hε h₁ h₂
  intro η he
  have hm' : Opt n (bill s ε η) ε (marked n s ε η) :=
    opt hd (h₁ η he).2 (fun _ ht => (canonical_upper hn hs hε he ht).1)
  have hu' : Opt n (plain s ε η) ε (unmarked n s ε η) :=
    opt hc (h₂ η he) (fun _ ht => (canonical_upper hn hs hε he ht).2)
  refine ⟨hm',hu',?_⟩
  rw [hm'.1.csInf_eq,hu'.1.csInf_eq]
  exact (h₁ η he).1

end Planar.BBX
