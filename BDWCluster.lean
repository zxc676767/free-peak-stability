import BCWCluster
import BDWDistance
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BDW
open Dimension NP NI BCW ND Ref
variable {n : ℕ} {ι : Type} [Fintype ι]
    {l : ι → Dual (n+1)} {h m a b g : ι → ℝ} {i j : ι}
    {K P U W S : Set (Space (n+1))} {p x : Space (n+1)}
    {s c d t r u v β δ : ℝ}

open HG BAP BBF YH BAT BAV BCQ
variable {H₀ : ℕ → Space (n+1) → ℝ} {D : ℕ → ℝ}


theorem cluster (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hk : PR.Solid K) (hz : p∈K) (hp : PR.Solid P)
    (hF : Facets (NJ.center K p) l h m) {f : ℝ → Space (n+1) → ℝ}
    (hf : Realizes s K P p f) (hd : ∀ j, 0<D j) (hD : Tendsto D atTop (𝓝 0))
    (hH : ∀ᶠ j in atTop, Law s (H₀ j) ∧ BL.mean (H₀ j)=Center.mu (n+1) s)
    (hmin : Tendsto (fun j => (BL.tv (f (D j)) (H₀ j) - FP.dist s (f (D j)))/D j)
      atTop (𝓝 0)) :
    ∃ (i : ℕ → ℕ) (W : ℕ → Set (Space (n+1))) (b : ℕ → ℝ) (Z : ℕ → Space (n+1))
      (β : ℝ) (x : Space (n+1)), StrictMono i ∧
      Tendsto b atTop (𝓝 β) ∧ Tendsto Z atTop (𝓝 x) ∧
      optimal (BCL.bill s l h (fun i => supVal P (l i)) m) β x ∧
      (∀ᶠ j in atTop, IsCompact (W j) ∧ Convex ℝ (W j) ∧ 0∈W j) ∧
      (∀ y>0, ∀ᶠ j in atTop, HI.slice (H₀ (i j)) (M (f (D (i j)))) y =
        BL.shell (W j) (D (i j) • Z j) (T s y+D (i j)*b j)) := by
  refine BCW.cluster hn hs hk hz hp hF hf hd hD hH ?_
  have ht := (distance hn hs hk hz hp hF hf).comp
    (show Tendsto D atTop (𝓝[>] 0) from
      tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall hd⟩)
  have h := ht.add hmin
  rw [add_zero] at h
  intro C hc
  filter_upwards [h.eventually_lt_const hc] with j hj
  simp only [Pi.add_apply,Function.comp_apply,←add_div,add_sub_cancel] at hj
  exact ((div_lt_iff₀ (hd j)).mp hj).le

end Planar.BDW
