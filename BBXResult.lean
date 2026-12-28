import BBXStrong
import BBXFacets
import BAQScalar
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


theorem scales (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hε : 0<ε) (he : ε<η) :
    marked n s ε η = area n ε*(η-ε)*IDE.score n s 0 1 1 ∧
    unmarked n s ε η = area n ε*(η-ε)*IDE.score n s 0 2 0 := by
  have hk := mul_pos (area_pos n hε) (sub_pos.mpr he)
  constructor
  · simpa only [marked,mul_zero,mul_one] using
      BAQ.score_scale hn hs (le_refl (0:ℝ)) zero_le_one zero_le_one hk.le
  simpa only [unmarked,mul_zero,mul_comm _ (2:ℝ),←mul_assoc] using
    BAQ.score_scale hn hs (le_refl (0:ℝ)) (by norm_num : (0:ℝ)≤2) (le_refl (0:ℝ)) hk.le

theorem strict (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hε : 0<ε) (he : ε<η) :
    unmarked n s ε η < marked n s ε η := by
  rw [(scales hn hs hε he).1,(scales hn hs hε he).2]
  exact mul_lt_mul_of_pos_left
    (IDE.gap hn hs le_rfl (by norm_num) le_rfl zero_le_one zero_le_one
      (by norm_num) zero_lt_one) (mul_pos (area_pos n hε) (sub_pos.mpr he))

def Winner (s ε η c a C : ℝ) (n : ℕ) :=
  ∀ (β : ℝ) (x : Space n), C ≤ totalCost s ε η c β x a ∧
    (totalCost s ε η c β x a = C ↔ β=1 ∧ x=mark n ε)

/-- The same dual test works simultaneously for every pair of sufficiently
small cuts and all translation and scale parameters. -/
theorem test (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ c∈Ioo (-1:ℝ) 1, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      unmarked n s ε η < marked n s ε η ∧
        Winner s ε η c (priceStar n s c) (marked n s ε η) n := by
  obtain ⟨l,L,hb⟩ := IP.bounds hn hs
  obtain ⟨d,hd,hscore,h₁,h₂,h₃,h₄,h₅⟩ := hb.2.2 0 1 1 le_rfl zero_le_one zero_le_one
  refine ⟨-d,YJ.flip hd,?_⟩
  filter_upwards [small hn hb.1 L] with ε h
  intro η he
  have hl : marked n s ε η =
      area n ε*(η-ε)*priceStar n s (-d)+area n ε*(η-ε)*price n s (-d) := by
    rw [(scales hn hs h.1.1 he).1,hscore,IDE.payoff];ring
  refine ⟨strict hn hs h.1.1 he,pair_unique he h.2.2 hl ?_⟩
  intro β x
  rw [hl]
  exact linear_bound hn h.1 h.2.1 hb.1 (by simpa only [neg_neg] using h₁) h₂ h₃ h₄ h₅ η β x

theorem uniform (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      unmarked n s ε η < marked n s ε η ∧
      ∃ c∈Ioo (-1:ℝ) 1, ∀ (β : ℝ) (x : Space n),
        marked n s ε η ≤ bill s ε η c β x ∧
          (bill s ε η c β x = marked n s ε η ↔ β=1 ∧ x=mark n ε) := by
  obtain ⟨c,hc,h⟩ := test hn hs
  filter_upwards [h] with ε hε
  intro η he
  exact ⟨(hε η he).1,c,hc,(hε η he).2⟩

end Planar.BBX
