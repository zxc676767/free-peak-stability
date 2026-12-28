import BATPull
import BAPProjection
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BAT
open Dimension ND Ref HG BAP YH XT
variable {n : ℕ} {s c d y t a z : ℝ} {K P W A : Set (Space (n+1))}
    {F : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {f g : Space (n+1) → ℝ}

variable {C : ℝ} {D : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  {Z : ℕ → Space (n+1)} {L : ℕ → Set (Space (n+1))}
  {G H : ℕ → Space (n+1) → ℝ}

set_option maxHeartbeats 600000 in
theorem window_lower (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (he : Jacobian e z) (hz' : 0<z) (hf : IsCompact F) (hv : Convex ℝ F)
    (hz : 0∈F) (ha : 0<a) (hk : IsCompact K) (hk' : ∀ x∈K, (e x).1≤0)
    (hg : window e F a ⊆ interior (planarZone e K))
    (hp : IsCompact P) (hp₀ : p∈P) (hp' : ∀ x∈P, (e x).1≤(e p).1)
    (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0)) (hZ : Tendsto Z atTop (𝓝 x))
    (hr : ∀ y>0, Tendsto (fun j => r j y) atTop (𝓝 (T s y)))
    (hw : ∀ᶠ j in atTop, IsCompact (L j) ∧ Convex ℝ (L j) ∧ 0∈L j)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y>0, level (G j) y=T s y • K + D j • P)
    (hH : ∀ᶠ j in atTop, Law s (H j))
    (hFit : ∀ y>0, ∀ᶠ j in atTop,
      HI.slice (H j) (M (G j)) y = BL.shell (L j) (D j • Z j) (r j y))
    (hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (H j)/(M (G j)*D j)≤C) :
    (-signedArea e F z p x)*ICZ.priceStar (n+1) s c*FG.J (n+1) s 0 ≤ C := by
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
  have ha' := (window_props hf hv hz ha e).1
  have hdm (y) (hy : 0<y) :
      ∀ᶠ j in atTop, k j y*(w (n+1) s y*tested (window e F a) (X j y) (L j) c/D j) ≤ B j y := by
    filter_upwards [hG,hH,hw,hFit y hy,(hr y hy).eventually_const_lt (T_pos s hy)]
      with j hj hj' hw' he' ht'
    exact single hk hp ha' hw'.1 hj.1 hj' hy ht' (hd j) hc (hj.2 y hy) he'

  have hu (y) (hy : 0<y) : ∀ᶠ j in atTop, IsCompact (X j y) := by
    filter_upwards [(hr y hy).eventually_const_lt (T_pos s hy)] with j hj
    exact pull_compact hk hp _ _ hj _
  have hx (y) (hy : 0<y) := model_probe he hz' hf hv hz ha hk hk' hg hp hp₀ hp' hd hD hZ
    (T_pos s hy) (hr y hy) (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  have hi := hall.mono fun _ hj => hj.1
  have hB := hall.mono fun _ hj => hj.2.1
  have hb := hall.mono fun _ hj => hj.2.2
  obtain ⟨i,M₀,hi',hm⟩ := projection hc ha' hd hw hu hx ht hi hB hb hdm
  have hh := hi'.tendsto_atTop
  have hlow := minkowski_lower (L:=L ∘ i) (B:=B ∘ i) (r:=r ∘ i) (k:=k ∘ i)
    hn hs hc he hz' hf hv hz ha hk hk' hg hp hp₀ hp'
    (fun j => hd (i j)) (hD.comp hh) (hZ.comp hh)
    (fun y hy => (hr y hy).comp hh) (hh.eventually hw) hm
    (fun y hy => (ht y hy).comp hh) (hh.eventually hi) (hh.eventually hB)
    (fun y hy => hh.eventually (hdm y hy))
  by_contra! hbad
  obtain ⟨b,h₁,h₂⟩ := exists_between hbad
  obtain ⟨j,hj,hj'⟩ := ((hlow b h₂).and (hh.eventually hb)).exists
  exact not_le_of_gt h₁ (hj.trans hj')

end Planar.BAT
