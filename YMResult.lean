import YMLower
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

theorem exact_distance (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop (𝓝 (YJ.joint s Y F / (2*volume.real Y))) := by
  have hlittle := ZW.automatic hk hr hd hd' hl hl' hs hG hE he
  exact tendsto_order.mpr ⟨lower hk hz hf hr hd hd' hl hl' hs hG,
    YU.upper hk hz hf hr hd hd' hl hl' hs hG hlittle⟩

theorem strict_iff (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (h₀ : (∫ ω, power Y ω*F ω ∂σ (m+2))=0) :
    QC.best Y F * XT.spread (m+2) s/(2*(volume.real Y*FG.J (m+2) s 0)) <
      YJ.joint s Y F/(2*volume.real Y) ↔ ¬∃ x, QC.best Y F = QC.cost Y F 0 x := by
  have hm := ZT.recovery_motion hk hz hf hr hd hd'
  have hu := YJ.gap_iff hm hs h₀
  have hp := hk.pos
  rw [YH.price_zero hm.pos hs,←mul_div_assoc] at hu
  rw [←mul_assoc, mul_comm (2*volume.real Y),←div_div,div_lt_div_iff_of_pos_right
    (mul_pos two_pos hp)]
  exact hu

end Planar.YM
