import YNResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YN
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

def Chart (s : ℝ) (G g : ℕ → Space (m+2) → ℝ) (d l : ℕ → ℝ)
    (t : ℝ) (b : ℕ → ℝ) (X : ℕ → Space (m+2)) (W : ℕ → Set (Space (m+2))) :=
  ∃ C : ℝ, ∀ᶠ j in atTop, PR.Solid (W j) ∧ 0∈interior (W j) ∧
      delta (W j) (trial s (l j) (d j) (G j) (b j) (X j) t)/(l j*d j) ≤ C ∧
      ∀ y>0, HI.slice (g j) (M (G j)) y =
        shell (W j) ((l j*d j) • X j) (T s y+2*l j+l j*d j*b j)

def Optimal (Y : Set (Space (m+2))) (F : Dir (m+2) → ℝ)
    (s : ℝ) (G g : ℕ → Space (m+2) → ℝ) (d l : ℕ → ℝ) :=
  ∃ (t β c : ℝ) (x : Space (m+2)) (b : ℕ → ℝ) (X : ℕ → Space (m+2))
      (W : ℕ → Set (Space (m+2))), 0<t ∧ (T s t)⁻¹=YH.q (m+2) s ∧
    Tendsto b atTop (𝓝 β) ∧ Tendsto X atTop (𝓝 x) ∧
    Chart s G g d l t b X W ∧ c∈Ioo (-1:ℝ) 1 ∧
    YJ.Balance (m+2) s c (YJ.posMass Y F β x) (YJ.negMass Y F β x) ∧
    YJ.fitScore s Y F β x = YJ.joint s Y F ∧
    Tendsto (fun j => ∫ ω, |YP.radial (trial s (l j) (d j) (G j) (b j) (X j) t)
      (W j) (l j*d j) ω - YJ.profile (m+2) s c (YJ.residual Y F β x ω)| ∂σ (m+2))
      atTop (𝓝 0)

theorem recenter (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hb : Tendsto b atTop (𝓝 β)) (hx : Tendsto X atTop (𝓝 x)) (ht : 0<t)
    (hw : Chart s G g d l t b X W) :
    ∃ τ>0, (T s τ)⁻¹=YH.q (m+2) s ∧ Chart s G g d l τ b X W := by
  obtain ⟨C,hw⟩ := hw
  let D := fun j => l j*d j
  let A := fun z j => trial s (l j) (d j) (G j) (b j) (X j) z
  have hn : 0<m+2 := by omega
  have hp (j) : 0<D j := mul_pos (hl j) (hd j)
  obtain ⟨z,hz',hq⟩ := YH.a_mean hn hs
  let τ := YH.b (m+2) s z
  have hτ : 0<τ := YH.b_pos hs ⟨hz'.1,hz'.2.trans zero_lt_one⟩
  have hA (y) (hy : 0<y) : ∀ᶠ j in atTop, PR.Solid (A y j) ∧ 0∈interior (A y j) :=
    (variable_geometry hk hz hr hl hl' hd' hG hb hx hy).2.2
  have ht' := YU.pair_limit hn hp (hA t ht) (hA τ hτ)
    (variable_diff hk hz hf hr hd hd' hl hl' hG hb hx ht hτ)
  have hE := ht'.1.eventually_lt_const (lt_add_one _)
  generalize hB : (∫ ω, |((T s t)⁻¹-(T s τ)⁻¹)*power Y ω*
      (F ω-(β+nu Y 0 ω x))| ∂σ (m+2))+1 = B at hE
  refine ⟨τ,hτ,hq,C+B,?_⟩
  filter_upwards [hw,hE,hA t ht,hA τ hτ] with j hj hj' hjt hjτ
  have hv := div_le_div_of_nonneg_right
    (delta_triangle hj.1.compact hjt.1.compact hjτ.1.compact) (hp j).le
  rw [add_div] at hv
  have hB' := hv.trans (add_le_add hj.2.2.1 hj'.le)
  exact ⟨hj.1,hj.2.1,hB',hj.2.2.2⟩

end Planar.YN
