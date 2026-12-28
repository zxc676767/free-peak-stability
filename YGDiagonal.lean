import YGSelect
import OURealize
import PCPositive

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- One family member at each index can test a bad budget, with all
normalized errors converging to the original limiting energy. -/
theorem bad_diagonal {n : ℕ} {A : ℕ → ℝ → Space n → ℝ} {q : ℕ → ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hf : ∀ᶠ j in atTop, (∀ t>0, Law s (A j t)) ∧
      Tendsto (fun t => V.errorV s (A j t)/t^2) (𝓝[>] 0) (𝓝 (q j)))
    (hq : Tendsto (fun j => q j/(d j)^2) atTop (𝓝 E)) (hL : 0<L) (hL' : E<L)
    (hb : ∃ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus n s ε /Real.sqrt ε < b/Real.sqrt L) :
    ∃ l : ℕ → ℝ, (∀ j, l j∈Ioo (0:ℝ) (d j)) ∧ Tendsto l atTop (𝓝 0) ∧
      Tendsto (fun j => V.errorV s (A j (l j))/(l j*d j)^2) atTop (𝓝 E) ∧
      ∀ᶠ j in atTop, FP.dist s (A j (l j))/(l j*d j)<b := by
  let P := fun (j : ℕ) (t : ℝ) => FP.dist s (A j t)/(t*d j)<b ∧
      dist (V.errorV s (A j t)/(t*d j)^2) (q j/(d j)^2)<d j
  have he : ∀ᶠ j in atTop, ∃ t∈Ioo (0:ℝ) (d j), P j t := by
    filter_upwards [hf,hq.eventually_lt_const hL'] with j hj hv
    exact select_bad hn hs (hd j) hL hj.1 hj.2 hv hb
  have pick (j : ℕ) : ∃ t∈Ioo (0:ℝ) (d j), (∃ u∈Ioo (0:ℝ) (d j), P j u) → P j t := by
    by_cases hv : ∃ u∈Ioo (0:ℝ) (d j), P j u
    · obtain ⟨u,hu,hv⟩ := hv
      exact ⟨u,hu,fun _ => hv⟩
    obtain ⟨t,h₁,h₂⟩ := exists_between (hd j)
    exact ⟨t,⟨h₁,h₂⟩,fun h => (hv h).elim⟩
  choose l hl hw using pick
  have hv := he.mono hw
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
    (fun j => (hl j).1.le) (fun j => (hl j).2.le)
  refine ⟨l,hl,ht,?_,hv.mono fun _ hj => hj.1⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hv,hd'.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp hq (ε/2) (half_pos hε)] with j hj hj' hj''
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add (hj.2.trans hj') hj'').trans_eq (add_halves ε))

/-- Only the eventual lower bound on recovery sequences is needed
for the unrestricted budget estimate. -/
def Lower (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (E : ℝ) :=
  ∀ {d l : ℕ → ℝ} {R : ℕ → Trial m} {G : ℕ → Space (m+2) → ℝ},
    Recovery K 0 2 F E d R → (∀ j, 0<d j) → Tendsto d atTop (𝓝 0) →
    (∀ j, 0<l j) → Tendsto l atTop (𝓝 0) →
    (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0,
      level (G j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
        l j • ((2:ℝ) • (R j).B)) →
    Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E) →
    ∀ b : ℝ, b<YJ.joint s K F/(2*volume.real K) →
      ∀ᶠ j in atTop, b≤FP.dist s (G j)/(l j*d j)

def Matches (s : ℝ) (K : Set (Space (m+2))) (F : Dir (m+2) → ℝ) (E : ℝ) :=
  ∀ {d l : ℕ → ℝ} {R : ℕ → Trial m} {G : ℕ → Space (m+2) → ℝ},
    Recovery K 0 2 F E d R → (∀ j, 0<d j) → Tendsto d atTop (𝓝 0) →
    (∀ j, 0<l j) → Tendsto l atTop (𝓝 0) →
    (∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0,
      level (G j) y = Ref.T s y • OQ.mid (R j).A (R j).B +
        l j • ((2:ℝ) • (R j).B)) →
    Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E) →
    Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (YJ.joint s K F/(2*volume.real K)))

theorem Matches.lower (h : Matches s K F E) : Lower s K F E := by
  intro d l R G hr hd hd' hl hl' hg he b hb
  exact ((h hr hd hd' hl hl' hg he).eventually_const_lt hb).mono fun _ hj => hj.le

end Planar.YG
