import BBXMinima
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BBX
open Dimension BAV YH ICZ
variable {n : ℕ} {s c ε η β l L C h a : ℝ} {x : Space n}


theorem margin_floor (hn : 1<n) (hl : 0<l) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioo (0:ℝ) 1 ∧
      0<side n ε ∧ 2^(n-1)*(l/2)≤margin n l L ε := by
  filter_upwards [small hn (half_pos hl) (L+l)] with ε h
  refine ⟨h.1,h.2.1,?_⟩
  have hp := mul_pos (area_pos n h.1.1) hl
  have hw := mul_lt_mul_of_pos_left (width_gt hn h.1) hp
  have hm := h.2.2
  unfold margin side at hm ⊢
  linarith only [hm,hp,hw]

/-- A single price and a strictly positive linear error coefficient, both
independent of the cut widths and all drift parameters. -/
theorem coercive (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ c∈Ioo (-1:ℝ) 1, ∃ k>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      ∀ (β : ℝ) (x : Space n),
        marked n s ε η + k*dist n ε β x ≤ bill s ε η c β x := by
  obtain ⟨l,L,hb⟩ := IP.bounds hn hs
  obtain ⟨d,hd,hscore,h₁,h₂,h₃,h₄,h₅⟩ := hb.2.2 0 1 1 le_rfl zero_le_one zero_le_one
  have h₁' : l≤price n s (-(-d)) := by simpa only [neg_neg] using h₁
  refine ⟨-d,YJ.flip hd,2^(n-1)*(l/2),mul_pos (by positivity) (half_pos hb.1),?_⟩
  filter_upwards [margin_floor hn hb.1 L] with ε h
  intro η he β x
  have hl : marked n s ε η =
      area n ε*(η-ε)*priceStar n s (-d)+area n ε*(η-ε)*price n s (-d) := by
    rw [(scales hn hs h.1.1 he).1,hscore,IDE.payoff];ring
  rw [hl]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.2.2 (dist_nn n ε β x))).trans
    (linear_bound hn h.1 h.2.1 hb.1 h₁' h₂ h₃ h₄ h₅ η β x)

theorem premium_id (s ε η c β : ℝ) (x : Space n) :
    bill s ε η c β x - plain s ε η c β x =
      area n ε * max (-resid ε η β x (total n)) 0 * (priceStar n s c-price n s c) := by
  change totalCost s ε η c β x (priceStar n s c) - totalCost s ε η c β x (price n s c) = _
  rw [totalCost,totalCost,row,row];ring

theorem forced (hn : 1<n) (hε : ε∈Ioo (0:ℝ) 1)
    (hd : dist n ε β x ≤ (η-ε)/(2*n)) :
    (η-ε)/2 ≤ -resid ε η β x (total n) := by
  have h₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hb := (le_div_iff₀ (by positivity : 0<(2:ℝ)*n)).mp hd
  have hw : width n ε ≤ (n:ℝ) := sub_le_self _ hε.1.le
  refine le_trans ?_ (diag hn hε η β x).1
  linarith only [hb,mul_le_mul_of_nonneg_right hw (dist_nn n ε β x)]

/-- Near optimality forces a negative contact residual. At every interior
test price at least half of the canonical contact surcharge survives. -/
theorem persistent (hn : 1<n) (hs : 0<1+(n:ℝ)*s) :
    ∃ k>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, ε<η →
      ∀ (β : ℝ) (x : Space n),
      (∀ c∈Ioo (-1:ℝ) 1, bill s ε η c β x ≤ marked n s ε η+k*((η-ε)/(2*n))) →
        (η-ε)/2 ≤ total n x-width n η ∧
        ∀ d∈Ioo (-1:ℝ) 1, area n ε*((η-ε)/2)*(priceStar n s d-price n s d)
          ≤ bill s ε η d β x-plain s ε η d β x := by
  obtain ⟨c,hc,k,hk,h⟩ := coercive hn hs
  refine ⟨k,hk,?_⟩
  filter_upwards [h,small hn zero_lt_one 1] with ε h₀ h₁
  intro η he β x hh
  have hd := le_of_mul_le_mul_left
    (le_of_add_le_add_left ((h₀ η he β x).trans (hh c hc))) hk
  have ht := forced hn h₁.1 hd
  constructor
  · rw [resid,mark_total hn] at ht
    linarith only [ht]
  intro d hd'
  rw [premium_id]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) (area_pos _ h₁.1.1).le)
    (sub_nonneg.mpr (IDE.premium hn hs hd').le)

end Planar.BBX
