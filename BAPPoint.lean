import BAPRead
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAP
open Dimension ND NP NJ OQ OP LU JGTV LK LT JS Ref
open YR
variable {m : ℕ} {s u v y : ℝ} {X : Set (Space (m+2))}
  {F : ℕ → Space (m+2) → ℝ} {g : Dir (m+2) → ℝ}
  {M : ℕ → Set (Space (m+2))} {e : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {o w : ℕ → Space (m+2)} {z : Space (m+2)}

set_option maxHeartbeats 900000 in
/-- First variation of the actual density sections at every fixed positive
height, including both exterior regions and the two endpoints. -/
theorem pointwise_full (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned X
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      M (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hy : 0<y) :
    (∀ᶠ j in atTop, PR.Solid (slice s u v (F j) (e j) (o j) (w j) z y) ∧
      0∈interior (slice s u v (F j) (e j) (o j) (w j) z y)) ∧
    Strong (fun j ω => (power (slice s u v (F j) (e j) (o j) (w j) z y) ω-power (M j) ω)/
      Real.sqrt (V.errorV s (F j)))
      (fun ω => ((m+2:ℕ):ℝ)*power X ω*((2*alpha s u v 0 y-1)*g ω)) := by
  have hn : 0<m+2 := by omega
  have hn' : 1<m+2 := by omega
  let Y := fun j => slice s u v (F j) (e j) (o j) (w j) z y
  have hgood := (hf.eventually (near_data _ _)).and (hf.eventually (near_cross hn hs h))
  have hy' : ∀ᶠ j in atTop, PR.Solid (Y j) := hgood.mono fun j hj =>
    slice_solid hj.1.1 hj.2.1 hj.2.2.1 (he j) (o j) (w j) z hy
  have hm : ∃ D>0, ∀ᶠ j in atTop,
      |volume.real (Y j)-1|≤D*(Real.sqrt (V.errorV s (F j)))^2 := by
    obtain ⟨D,hD,hi⟩ := near_volumes hn hs h hy y
    refine ⟨D,hD,?_⟩
    filter_upwards [hf.eventually hi,hgood] with j hj hj'
    unfold Y
    rw [slice_vol (he j),Real.sq_sqrt hj'.1.2.le]
    exact hj 0 y ⟨le_rfl,le_rfl⟩
  have ha := (alpha_limit hn hs h hy).comp hf
  have hg := between hn' hal ha hy' hm
  have h₀ := midpoint hn' hal
  suffices h₁ : (∀ᶠ j in atTop, PR.Solid (Y j) ∧ 0∈interior (Y j)) ∧
      Strong (fun j ω => (power (Y j) ω-power (move (normalized (F j) v (e j) (o j))
        (-w j) z) ω)/Real.sqrt (V.errorV s (F j)))
        (fun ω => ((m+2:ℕ):ℝ)*power X ω*(2*alpha s u v 0 y*g ω)) by
    refine ⟨h₁.1,(h₁.2.sub h₀).congr (Eventually.of_forall fun j ω => ?_) (fun ω => by ring)⟩
    unfold Y
    ring
  apply hg
  rcases lt_or_ge y u with hl|hl
  · right;left
    filter_upwards [hgood] with j hj
    obtain ⟨hv,hu⟩ := anchors hn h hj.1.1 hj.2.1 hj.2.2.1 (e j) (o j) (w j) z
    rw [←hv,←hu]
    exact (exterior h hj.1.1 hj.2.2.1 (e j) (o j) (w j) z hy).1 hl
  rcases le_or_gt y v with hr|hr
  · left
    filter_upwards [hgood] with j hj
    obtain ⟨hv,hu⟩ := anchors hn h hj.1.1 hj.2.1 hj.2.2.1 (e j) (o j) (w j) z
    rw [←hv,←hu]
    exact inner h hj.1.1 hj.2.2.1 (e j) (o j) (w j) z ⟨hl,hr⟩
  right;right
  filter_upwards [hgood] with j hj
  obtain ⟨hv,hu⟩ := anchors hn h hj.1.1 hj.2.1 hj.2.2.1 (e j) (o j) (w j) z
  rw [←hv,←hu]
  exact (exterior h hj.1.1 hj.2.2.1 (e j) (o j) (w j) z hy).2 hr

theorem pointwise (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned X
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      M (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hy : 0<y) :
    Strong (fun j ω => (power (slice s u v (F j) (e j) (o j) (w j) z y) ω-power (M j) ω)/
      Real.sqrt (V.errorV s (F j)))
      (fun ω => ((m+2:ℕ):ℝ)*power X ω*((2*alpha s u v 0 y-1)*g ω)) :=
  (pointwise_full (o:=o) (w:=w) (z:=z) hs h hf he hal hy).2

theorem pointwise_data (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hf : Tendsto F atTop (near (m+2) s))
    (he : ∀ j, MeasurePreserving (e j) volume volume)
    (hal : Aligned X
      (fun j => move (normalized (F j) v (e j) (o j)) (-w j) z)
      (fun j => move (normalized (F j) u (e j) (o j)) (w j) z)
      M (fun j => Real.sqrt (V.errorV s (F j))) g)
    (hy : 0<y) :
    ∀ᶠ j in atTop, PR.Solid (slice s u v (F j) (e j) (o j) (w j) z y) ∧
      0∈interior (slice s u v (F j) (e j) (o j) (w j) z y) :=
  (pointwise_full (o:=o) (w:=w) (z:=z) hs h hf he hal hy).1

end Planar.BAP
