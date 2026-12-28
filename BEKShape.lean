import BEKPositions
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEK
open Dimension ND NP NJ OP OT OQ BL HG JS LU Ref YR BAR BAG IGH
variable {m : ℕ} {s u v : ℝ} {K : Set (Space (m+2))} {p : Space (m+2)}
    {F : Dir (m+2) → ℝ} {P Q : ℕ → Space (m+2) → ℝ}
    {A B H : ℕ → Set (Space (m+2))}

variable {q z : Space (m+2)} {d : ℕ → ℝ}

/-- A fit at q for which enlarging the contact set to that of z does not
increase the mass of negative residuals. -/
def SameMass (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ)
    (q z : Space (m+2)) : Prop :=
  ∃ b x, IGM.fit s K F (ICW.supportMask K q) b x = IGM.peak s K F q ∧
    IDE.contactMass (σ (m+2)) (ICW.contact K q) (YJ.residual K F b x) =
    IDE.contactMass (σ (m+2)) (ICW.contact K z) (YJ.residual K F b x)

theorem same_iff (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F)
    (hc : ICW.contact K q ⊆ ICW.contact K z) :
    IGH.model s K F q = IGH.model s K F z ↔ SameMass s K F q z := by
  obtain ⟨_,_,_,ho⟩ := IGH.motion ha hs
  have hl : ICW.supportMask K q ≤ᵐ[σ (m+2)] ICW.supportMask K z := by
    filter_upwards [ICW.mask_ae ha.body ha.center] with ω hw
    exact fun hω => (hw z).mp (hc ((hw q).mpr hω))
  rw [model_eq_iff ha he]
  simp only [SameMass,IDE.contactMass,
    Measure.restrict_congr_set (ICW.contact_mask ha.body ha.center q),
    Measure.restrict_congr_set (ICW.contact_mask ha.body ha.center z)]
  exact (IGM.compare ho (by omega) hs
    (ICW.mask_compact ha.center ha.body q).measurableSet
    (ICW.mask_compact ha.center ha.body z).measurableSet hl).2

/-- Classify all maximizing marks from the maximizing extreme points.
The criterion also applies to a non-extreme point in a flat face. -/
theorem position_iff (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) (hq : q∈K) :
    q∈positions s K F ↔
    ∃ z ∈ K.extremePoints ℝ, z∈positions s K F ∧
      ICW.contact K q ⊆ ICW.contact K z ∧ SameMass s K F q z := by
  constructor
  · intro hx
    obtain ⟨z,hz,hc⟩ := ICW.extreme_contact ha.body.compact hq
    have hg := upward hs hm ha he hx hz.1 hc
    exact ⟨z,hz,hg,hc,(same_iff hs ha he hc).mp (hx.2.trans hg.2.symm)⟩
  rintro ⟨z,_,hz,hc,hw⟩
  exact ⟨hq,((same_iff hs ha he hc).mpr hw).trans hz.2⟩

/-- Either every mark is optimal and has an ordinary minimizing fit
with nonnegative contact residuals, or every optimal mark incurs a
strict premium and lies on a boundary of positive contact measure. -/
theorem dichotomy (hs : 0<1+((m+2:ℕ):ℝ)*s) (hm : ModelBound m s)
    (ha : Aligned K A B H d F) (he : 0<OR.relaxed K F) (hp : p∈positions s K F) :
    (IGH.base s K F=BDP.C m s ∧ positions s K F=K ∧ ∀ q∈K, IGH.Clear s K F q) ∨
    (IGH.base s K F<BDP.C m s ∧ ¬StrictConvex ℝ K ∧
      ∀ q∈positions s K F, q∈frontier K ∧ 0<σ (m+2) (ICW.contact K q) ∧
        ¬IGH.Clear s K F q) := by
  obtain ⟨_,hclear,_,hsand⟩ := (IGH.report ha hs).2.2 he
  obtain ⟨R,_,hR⟩ := IDE.star_cap (by omega) hs
  have hb (q) := (hsand R hR q).1
  rcases ((hb p).trans_eq hp.2).eq_or_lt with hh|hh
  · have hmax (q) (hq : q∈K) := le_antisymm (hm ha hq he) (hh.symm.trans_le (hb q))
    exact Or.inl ⟨hh,Subset.antisymm (fun _ hx => hx.1) (fun q hq => ⟨hq,hmax q hq⟩),
      fun q hq => (hclear q).mp ((hmax q hq).trans hh.symm)⟩
  have hn (q) (hq : q∈positions s K F) : ¬IGH.Clear s K F q :=
    fun hc => hh.ne (((hclear q).mpr hc).symm.trans hq.2)
  refine Or.inr ⟨hh,fun h => hn p hp (BAR.clear_of_shape hs ha hp.1 (Or.inr (Or.inl h))),
    fun q hq => ⟨⟨subset_closure hq.1,?_⟩,?_,hn q hq⟩⟩
  · exact fun hi => hn q hq (BAR.clear_of_shape hs ha hq.1 (Or.inl hi))
  exact pos_iff_ne_zero.mpr fun h₀ =>
    hn q hq (BAR.clear_of_shape hs ha hq.1 (Or.inr (Or.inr h₀)))

end Planar.BEK
