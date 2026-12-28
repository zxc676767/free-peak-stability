import BEQScale
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEQ
open Dimension ND NP NJ OP OQ
variable {n : ℕ} {K X Y : Set (Space (n+2))}
  {S T A B U : ℕ → Set (Space (n+2))}
  {s c v e E : ℝ} {p : Space (n+2)}
  {F : Dir (n+2) → ℝ} {ε δ : ℕ → ℝ}

theorem Control.limit (h : Control s c K p S ε δ) (hk : PR.Solid K)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j)) (hh : Near K U)
    {D : ℕ → ℝ} (hd : ∀ᶠ j in atTop, δ j ≤ D j) :
    Tendsto (fun j => change (S j) (BDN.enlarge (S j) p (ε j)) (U j)/D j) atTop (𝓝 0) ∧
    Tendsto (fun j => BEP.difference s c (S j) p (ε j) (U j)/D j) atTop (𝓝 0) := by
  have he := h.errors hk hu hh hd
  constructor <;> rw [tendsto_zero_iff_abs_tendsto_zero]
  · exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (he.mono fun _ hj => hj.1) h.2.1
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (he.mono fun _ hj => hj.2) h.2.1

/-- The two one-sided estimates needed for the transfer use the same
vanishing additive allowance δ. -/
theorem Control.upper (h : Control s c K p S ε δ) (hk : PR.Solid K)
    (hu : ∀ᶠ j in atTop, PR.Solid (U j)) (hh : Near K U)
    {D : ℕ → ℝ} (hd : ∀ᶠ j in atTop, δ j ≤ D j) :
    let T := fun j => BDN.enlarge (S j) p (ε j)
    ∀ᶠ j in atTop,
      Real.sqrt (Q (T j) (T j) (U j))/D j ≤ Real.sqrt (Q (S j) (S j) (U j))/D j + δ j ∧
      BEO.value s c (S j) (BEO.field (S j) (U j)) (BDN.artificial (S j) p (ε j))/D j ≤
        BEO.value s c (T j) (BEO.field (T j) (U j))
          (ICW.contact (T j) (BDN.point p (ε j)))/D j + δ j := by
  dsimp only
  filter_upwards [h.errors hk hu hh hd] with j hj
  obtain ⟨he,hp⟩ := hj
  rw [change,sub_div] at he
  rw [BEP.difference,sub_div] at hp
  exact ⟨sub_le_iff_le_add'.mp (le_trans (le_abs_self _) he),
    sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hp)⟩

theorem transfer (hk : PR.Solid K) (hi : 0∈interior K)
    (hs : 0<1+((n+2:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1) (h : BDN.Marked K p 2 F E S A B) :
    let T := fun j => BDN.enlarge (S j) p (OQ.shrink j)
    ∃ δ : ℕ → ℝ, (∀ j, 0<δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ U : ℕ → Set (Space (n+2)), (∀ j, PR.Solid (U j)) → Near K U →
        Tendsto (fun j =>
          (Real.sqrt (Q (T j) (T j) (U j))-Real.sqrt (Q (S j) (S j) (U j)))/δ j)
          atTop (𝓝 0) ∧
        Tendsto (fun j =>
          (BEO.value s c (S j) (BEO.field (S j) (U j)) (BDN.artificial (S j) p (OQ.shrink j)) -
            BEO.value s c (T j) (BEO.field (T j) (U j))
              (ICW.contact (T j) (BDN.point p (OQ.shrink j))))/δ j)
          atTop (𝓝 0) := by
  obtain ⟨δ,hδ⟩ := slow hk hi hs hc h.coupled
  exact ⟨δ,hδ.1,hδ.2.1,fun U hu hh =>
    hδ.limit hk (Eventually.of_forall hu) hh (Eventually.of_forall fun _ => le_rfl)⟩

end Planar.BEQ
