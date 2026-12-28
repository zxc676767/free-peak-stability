import YJResult
import YMPoint
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YM
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

open YJ

theorem full (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t)
    (hw : ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j) ∧
      delta (W j) (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j) ≤ C ∧
      ∀ y>0, HI.slice (g j) (M (G j)) y =
        shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j))
    (hg : ∀ᶠ j in atTop, Law s (g j))
    (hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (g j)/(M (G j)*(l j*d j)) ≤ C') :
    fitScore s Y F β x * FG.J (m+2) s 0 ≤ C' := by
  let D := fun j => l j*d j
  let U := YJ.residual Y F β x
  let A := fun z j => trial s (l j) (d j) (G j) (b j) (X j) z
  have hn : 0<m+2 := by omega
  have hp (j) : 0<D j := mul_pos (hl j) (hd j)
  have hi : Integrable U (σ (m+2)) :=
    residual_int (ZT.recovery_motion hk hz hf hr hd hd') β x
  obtain ⟨c,hc,he⟩ := balance_exists hn hs (plus_nn (σ (m+2)) U) (minus_nn (σ (m+2)) U)
  have hval : fitScore s Y F β x = _ :=
    score_eq hn hs (plus_nn _ _) (minus_nn _ _) hc he
  rw [hval]
  obtain ⟨z,hz',hq⟩ := YH.a_mean hn hs
  let τ := YH.b (m+2) s z
  have hτ : 0<τ := YH.b_pos hs ⟨hz'.1,hz'.2.trans zero_lt_one⟩
  have hA (y) (hy : 0<y) : ∀ᶠ j in atTop, PR.Solid (A y j) ∧ 0∈interior (A y j) :=
    (variable_geometry hk hz hr hl hl' hd' hG hb hx hy).2.2
  have ht' := YU.pair_limit hn hp (hA t ht) (hA τ hτ)
    (variable_diff hk hz hf hr hd hd' hl hl' hG hb hx ht hτ)
  have hE := ht'.1.eventually_lt_const (lt_add_one _)
  have hu := (hG.and hg).mono fun j h => budget h.1.1 h.2 (hp j) hc
  refine YF.bound (B:=fun j => charged (G j) (g j) (D j) c)
    (h:=fun j => YP.up U (A τ j) (W j) (D j))
    (k:=fun j => YP.down U (A τ j) (W j) (D j)) hn hs hc
    (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2.1)
    ((hu.and hC).mono fun _ h => h.1.2.2.trans h.2) ?_ ?_
  · generalize hB : (∫ ω, |((T s t)⁻¹-(T s τ)⁻¹)*power Y ω*
        (F ω-(β+nu Y 0 ω x))| ∂σ (m+2))+1 = B at hE
    refine ⟨C+B,?_⟩
    filter_upwards [hw,hE,hA t ht,hA τ hτ] with j hj hj' hjt hjτ
    have hg' := YP.bounds hn hi hjτ.1 hjτ.2 hj.1 hj.2.1 (hp j)
    have hv := div_le_div_of_nonneg_right
      (delta_triangle hj.1.compact hjt.1.compact hjτ.1.compact) (hp j).le
    rw [add_div] at hv
    have hB' := hv.trans (add_le_add hj.2.2.1 hj'.le)
    exact ⟨hg'.1.trans hB',hg'.2.trans hB'⟩
  intro p hp' u v hu' hv' y hy
  have hm : Strong (fun j ω => (power (A y j) ω-power (A τ j) ω)/(((m+2:ℕ):ℝ)*D j))
      (fun ω => ((T s y)⁻¹-YH.q (m+2) s)*U ω) := by
    refine (variable_diff hk hz hf hr hd hd' hl hl' hG hb hx hy hτ).congr
      (Eventually.of_forall fun _ _ => rfl) (fun ω => ?_)
    rw [←hq,mul_assoc]
    rfl
  exact point (G:=G) (g:=g) (W:=W) (X:=X) hb hd hd' hl hl'
    (((hG.and hg).and hw).mono fun _ hj =>
      ⟨hj.1.1.1,hj.1.2,hj.2.1,hj.2.2.1,hj.2.2.2.2⟩)
    hi hy (hA τ hτ) (hA y hy) hm p hp' hu' hv'

end Planar.YM
