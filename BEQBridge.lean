import BEQResult
import BEXResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEQ
open Dimension ND NP NJ OP OQ
variable {n : ℕ} {K X Y : Set (Space (n+2))}
  {S T A B U : ℕ → Set (Space (n+2))}
  {s c v e E : ℝ} {p : Space (n+2)}
  {F : Dir (n+2) → ℝ} {ε δ : ℕ → ℝ}

/-- The uniform scale can be taken admissible for every index of the
discrete Minkowski perturbation, including the finitely many early ones. -/
theorem choose_scale (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h : BDN.Coupled K p S ε)
    {M : ℝ} (hm : 0<M) :
    ∃ δ, Control s c K p S ε δ ∧ ∀ j, δ j*M≤1/2 := by
  obtain ⟨δ,hδ⟩ := slow hk hi hs hc h
  let D := fun j => min (δ j) ((1/2)/M)
  have hv : 0<(1/2:ℝ)/M := by positivity
  have he : δ =ᶠ[atTop] D := (hδ.2.1.eventually_lt_const hv).mono fun _ hj =>
    (min_eq_left hj.le).symm
  refine ⟨D,⟨fun j => lt_min (hδ.1 j) hv,hδ.2.1.congr' he,?_⟩,
    fun j => (le_div_iff₀ hm).mp (min_le_right (δ j) _)⟩
  filter_upwards [he,hδ.2.2] with j hj hb
  rw [←hj]
  exact hb

/-- The comparison on actual marked facets and the change of base in
the energy use only one additive error, uniform over the test bodies. -/
theorem Control.bridge (h : Control s c K p S OQ.shrink δ) (hk : PR.Solid K)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hm : BDN.Marked K p 2 F E S A B)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j)) (hh : Near K U)
    {D a : ℕ → ℝ} (hd : ∀ᶠ j in atTop, δ j ≤ D j)
    (ha : ∀ᶠ j in atTop, a j ≤ BEO.value s c (S j) (BEO.field (S j) (U j))
      (BDN.artificial (S j) p (OQ.shrink j))/D j) :
    let T := fun j => BDN.enlarge (S j) p (OQ.shrink j)
    let z := fun j => BDN.point p (OQ.shrink j)
    ∀ᶠ j in atTop,
      Real.sqrt (Q (T j) (T j) (U j))/D j ≤ Real.sqrt (Q (S j) (S j) (U j))/D j + δ j ∧
      ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (n+2)) (g b : ι → ℝ),
        BCW.Facets (NJ.center (T j) (z j)) l g b ∧
        a j ≤ BCQ.value (BCL.bill s l g (fun i => supVal (U j) (l i)) b)/D j + δ j := by
  dsimp only
  filter_upwards [h.upper hk hu hh hd,hu,hd,ha] with j hj hy hD hb
  exact ⟨hj.1,BEX.scaled (hm.coupled.solid j) (hm.coupled.origin j) (hm.poly j)
    hy hs hc ((h.1 j).trans_le hD) (hb.trans hj.2)⟩

end Planar.BEQ
