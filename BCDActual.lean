import BCDTotal
import BCDOverlap
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCD
open Dimension ND Ref HG BAP YH XT BAT
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {C : ℝ} {ι : Type*} [Fintype ι] {V : ι → Set (Space (n+1))} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}

theorem bundle (hk : IsCompact K) (hp : IsCompact P) (ha : ∀ i, IsCompact (V i))
    (hdis : ∀ i j, i≠j → ∀ x∈V i, x∈V j → x=0) (hw : IsCompact W)
    (hf : Law s f) (hg : Law s g) (hy : 0<y) (ht : 0<t) (hd : 0<d) (hc : c∈Ioo (-1:ℝ) 1)
    (hi : level f y=T s y • K + d • P)
    (hj : HI.slice g (M f) y = BL.shell W (d • x) t) :
    (∑ i, (t/T s y)^(n+1) * (w (n+1) s y*tested (V i) (pull K P (T s y) d t x) W c/d))
      ≤ YM.charged f g d (-c) y := by
  let U := pull K P (T s y) d t x
  have hu : IsCompact U := pull_compact hk hp _ _ ht _
  have hh := BCD.assembly hu hw hc ha hdis
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have ht' := T_pos s hy
  rw [pull_price hf hg hy ht hi hj c]
  have ht'' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hd.le)
    (show 0≤Real.exp (-y)*t^(n+1) by positivity)
  refine le_trans (le_of_eq ?_) ht''
  unfold w
  unfold U
  field_simp
  ring

set_option maxHeartbeats 600000 in
/-- Sum contact prices at all faces selected by m. Other windows use the ordinary price.
Distinct windows are allowed to meet at the common apex. -/
theorem actual (m : ι → Prop) [DecidablePred m] {A₀ : ι → ℝ} (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : IsCompact K) (hp : IsCompact P)
    (ha : ∀ i, IsCompact (V i)) (hdis : ∀ i j, i≠j → ∀ x∈V i, x∈V j → x=0)
    (ho : ∀ i, m i → Convex ℝ (V i)) (h0 : ∀ i, m i → 0∈V i)
    (hflat : ∀ i, m i → Flat (V i) K)
    (hd : ∀ j, 0<D j)
    (hx : ∀ i, ∀ y>0, Tendsto (fun j => probe (V i) K
      (pull K P (T s y) (D j) (r j y) (Z j)) (D j) 1) atTop (𝓝 (A₀ i*(T s y)⁻¹)))
    (hx' : ∀ i, m i → ∀ y>0, ∀ t∈Ioc (0:ℝ) 1, Tendsto (fun j => probe (V i) K
      (pull K P (T s y) (D j) (r j y) (Z j)) (D j) t) atTop (𝓝 (A₀ i*(T s y)⁻¹*t^n)))
    (hr : ∀ y>0, Tendsto (fun j => r j y) atTop (𝓝 (T s y)))
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hFit : ∀ y>0, ∀ᶠ j in atTop,
      HI.slice (H j) (M (G j)) y = BL.shell (L j) (D j • Z j) (r j y))
    (hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*D j)≤C) :
    (∑ i, if m i then BBX.contact (n+1) s c (A₀ i) else BBX.ordinary (n+1) s c (A₀ i))*
      FG.J (n+1) s 0 ≤ C := by
  let X := fun j y => pull K P (T s y) (D j) (r j y) (Z j)
  let B := fun j => YM.charged (G j) (H j) (D j) (-c)
  let k := fun j y => (r j y/T s y)^(n+1)
  have ht (y) (hy : 0<y) : Tendsto (fun j => k j y) atTop (𝓝 1) := by
    have hh := ((hr y hy).div_const (T s y)).pow (n+1)
    rw [div_self (T_pos s hy).ne',one_pow] at hh
    exact hh
  have hall : ∀ᶠ j in atTop, IntegrableOn (B j) (Ioi 0) ∧ (∀ y>0, 0≤B j y) ∧
      (∫ y in Ioi 0, B j y)≤C := by
    filter_upwards [hG,hH,hC] with j hj hu htv
    obtain ⟨hi,hb,he⟩ := YM.budget hj.1 hu (hd j) (YJ.flip hc)
    exact ⟨hi,hb,he.trans htv⟩
  have hdm (i) (y) (hy : 0<y) :
      ∀ᶠ j in atTop, k j y*(w (n+1) s y*tested (V i) (X j y) (L j) c/D j) ≤ B j y := by
    filter_upwards [hG,hH,hw,hFit y hy,(hr y hy).eventually_const_lt (T_pos s hy)]
      with j hj hj' hw' he' ht'
    exact single hk hp (ha i) hw'.1 hj.1 hj' hy ht' (hd j) hc (hj.2 y hy) he'

  have hu (y) (hy : 0<y) : ∀ᶠ j in atTop, IsCompact (X j y) := by
    filter_upwards [(hr y hy).eventually_const_lt (T_pos s hy)] with j hj
    exact pull_compact hk hp _ _ hj _
  have hTotal (y) (hy : 0<y) :
      ∀ᶠ j in atTop, ∑ i, BBW.part (n+1) s c D L X k (V i) j y ≤ B j y := by
    filter_upwards [hG,hH,hw,hFit y hy,(hr y hy).eventually_const_lt (T_pos s hy)]
      with j hj hj' hw' he' ht'
    exact bundle hk hp ha hdis hw'.1 hj.1 hj' hy ht' (hd j) hc (hj.2 y hy) he'
  have hi := hall.mono fun _ hj => hj.1
  have hB := hall.mono fun _ hj => hj.2.1
  have hb := hall.mono fun _ hj => hj.2.2
  exact total m hn hs hc ha hd hw hu hx ht hi hB hb hdm hTotal ho h0 hflat hx'

end Planar.BCD


