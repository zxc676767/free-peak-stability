import BEQBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEQ
open Dimension ND NP NJ OP OQ
variable {n : ℕ} {K X Y : Set (Space (n+2))}
  {S T A B U : ℕ → Set (Space (n+2))}
  {s c v e E : ℝ} {p : Space (n+2)}
  {F : Dir (n+2) → ℝ} {ε δ : ℕ → ℝ}

/-- The estimates are simultaneous over the entire compact class.
The scale is chosen before any perturbation body is chosen. -/
def Control (s c : ℝ) (K : Set (Space (n+2))) (p : Space (n+2))
    (S : ℕ → Set (Space (n+2))) (ε δ : ℕ → ℝ) : Prop :=
  (∀ j, 0<δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ Y, Window K Y →
      |change (S j) (BDN.enlarge (S j) p (ε j)) Y| ≤ δ j ^ 2 ∧
      |BEP.difference s c (S j) p (ε j) Y| ≤ δ j ^ 2

theorem slow (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h : BDN.Coupled K p S ε) :
    ∃ δ, Control s c K p S ε δ := by
  let P (j : ℕ) (e : ℝ) := 0<e ∧ ∀ Y, Window K Y →
    |change (S j) (BDN.enlarge (S j) p (ε j)) Y| ≤ e ^ 2 ∧
    |BEP.difference s c (S j) p (ε j) Y| ≤ e ^ 2
  have hh (e : ℝ) (he : 0<e) : ∀ᶠ j in atTop, P j e := by
    have hp : 0<e^2 := by positivity
    have hR := (hk.compact.cthickening (r:=1)).isBounded
    filter_upwards [uniform hk h.body h.solid h.nearA h.nearP hp,
      BEP.uniform (by omega) hs hc hk hi h (Metric.diam (cthickening 1 K)) hp]
      with j hu hv
    exact ⟨he,fun Y hY => ⟨(hu Y hY).le,
      (hv Y hY.1 (Metric.diam_mono hY.2.1 hR)).le⟩⟩
  obtain ⟨D,hD,hP⟩ := OR.diagonal P hh
  let δ (j : ℕ) := if 0 < D j then D j else OQ.shrink j
  have heq : D =ᶠ[atTop] δ := by
    filter_upwards [hP] with j hj
    exact (if_pos hj.1).symm
  refine ⟨δ,fun j => ?_,hD.congr' heq,?_⟩
  · unfold δ
    split
    · assumption
    exact (OQ.shrink_in j).1
  filter_upwards [hP,heq] with j hj he
  rw [←he]
  exact hj.2

theorem eventual_window (hk : PR.Solid K) (hu : ∀ᶠ j in atTop, PR.Solid (U j)) (hh : Near K U) :
    ∀ᶠ j in atTop, Window K (U j) := by
  let V := fun j => if PR.Solid (U j) then U j else K
  have he : U =ᶠ[atTop] V := hu.mono fun _ hj => (if_pos hj).symm
  have hv (j : ℕ) : PR.Solid (V j) := by
    unfold V
    split
    · assumption
    exact hk
  have he' : Near K V := by
    unfold Near at *
    exact hh.congr' (he.mono fun j hj => congrArg (hausdorffDist K) hj)
  filter_upwards [eventual hk hv he',he] with j hj he
  exact he.symm ▸ hj

theorem scaled {x d r : ℝ} (hd : 0<d) (hr : d≤r) (hx : |x|≤d^2) :
    |x/r| ≤ d := by
  rw [abs_div,abs_of_pos (hd.trans_le hr)]
  exact (div_le_iff₀ (hd.trans_le hr)).mpr (hx.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hr hd.le))

/-- A slower positive scale can be substituted even after selecting
the test sequence. Both scaled errors are bounded by the original δ. -/
theorem Control.errors (h : Control s c K p S ε δ) (hk : PR.Solid K)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j)) (hh : Near K U)
    {D : ℕ → ℝ} (hd : ∀ᶠ j in atTop, δ j ≤ D j) :
    ∀ᶠ j in atTop,
      |change (S j) (BDN.enlarge (S j) p (ε j)) (U j)/D j| ≤ δ j ∧
      |BEP.difference s c (S j) p (ε j) (U j)/D j| ≤ δ j := by
  filter_upwards [eventual_window hk hu hh,h.2.2,hd] with j hj hb hd'
  obtain ⟨h₁,h₂⟩ := hb _ hj
  exact ⟨scaled (h.1 j) hd' h₁,scaled (h.1 j) hd' h₂⟩

end Planar.BEQ
