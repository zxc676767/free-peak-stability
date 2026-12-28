import BARLoss
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAR
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR
variable {m : ℕ} {s u v y a b c : ℝ}
variable {K : Set (Space (m+2))} {J U : ℕ → Set (Space (m+2))} {z x p : Space (m+2)}
  {F L : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ} {E : ℕ → Space (m+2) ≃L[ℝ] Space (m+2)}
  {O W : ℕ → Space (m+2)}
open BAG IGH
variable {A B : ℕ → Set (Space (m+2))} {d : ℕ → ℝ} {r C : ℝ}

theorem bounds (hs : 0<1+((m+2:ℕ):ℝ)*s) (_h : Roots (m+2) s u v)
    (hal : Aligned K A B J d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (hr : Best s P r) (hr' : 0<r) :
    0<OR.relaxed K F ∧ r≤factor s u v*IGM.peak s K F p/2 ∧
      factor s u v*IGM.peak s K F p/2≤IGH.model s K F p := by
  have hl := ge_of_tendsto (loss_limit ht hr) (loss_nonneg hQ)
  have hi := sub_nonneg.mp hl
  have he : 0<OR.relaxed K F := by
    refine lt_of_le_of_ne (OR.attain hal).1 ?_
    intro he
    rw [IGH.zero hal hs he.symm p,mul_zero,zero_div] at hi
    exact not_le_of_gt hr' hi
  have hf : factor s u v^2*OR.relaxed K F≤1 := by rw [factor_sq]; exact hb.1
  exact ⟨he,hi,BAQ.model_upper hs (IGH.report hal hs) hal.unit hf p⟩

def Spent (m : ℕ) (s u v : ℝ) (P : ℕ → Space (m+2) → ℝ) (E : ℝ) :=
  Tendsto (fun j => ∫ y in Ioi (0:ℝ),
      |OP.bills s u v (P j) y-OT.sharpWeight m s u v y*E|) atTop (𝓝 0) ∧
  Tendsto (fun j => OP.offsetCost s u v (P j)) atTop (𝓝 0)

theorem equality (hs : 0<1+((m+2:ℕ):ℝ)*s) (h : Roots (m+2) s u v)
    (hal : Aligned K A B J d F)
    (hb : OW.Budget s u v P (OR.relaxed K F))
    (hQ : ∀ᶠ j in atTop, Law s (Q j) ∧ BL.mean (Q j)=Center.mu (m+2) s)
    (ht : Tendsto (fun j => BL.tv (P j) (Q j)/BAH.rate s P j) atTop
      (𝓝 (factor s u v*IGM.peak s K F p/2)))
    (he : 0<OR.relaxed K F) :
    Best s P (IGH.model s K F p) ↔
      Spent m s u v P (OR.relaxed K F) ∧ Tendsto (loss s P Q) atTop (𝓝 0) := by
  have hf := factor_pos h
  have hs' : 0<IGH.model s K F p := by
    obtain ⟨M,_,hM⟩ := IDE.star_cap (by omega) hs
    obtain ⟨hb,_,_,hm⟩ := (IGH.report hal hs).2.2 he
    exact hb.1.trans_le (hm M hM p).1
  have key : IGH.model s K F p=factor s u v*IGM.peak s K F p/2 ↔
      Spent m s u v P (OR.relaxed K F) := by
    rw [←sub_eq_zero,split hal he,mul_eq_zero,or_iff_right hs'.ne',saturated hf he,
      factor_sq]
    exact hb.2.2
  rw [loss_zero ht,←key]
  constructor
  · intro hr
    obtain ⟨_,h₁,h₂⟩ := bounds hs h hal hb hQ ht hr hs'
    exact ⟨le_antisymm h₁ h₂,(le_antisymm h₁ h₂) ▸ hr⟩
  exact fun ⟨hx,hy⟩ => hx.symm ▸ hy

end Planar.BAR
