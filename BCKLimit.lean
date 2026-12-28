import BCSShift
import BCTResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCK
open BCL BCS BCT YH
variable {n : ℕ} {s c V : ℝ} {ι : Type*} [Fintype ι] {m : ι → ℝ}
  {α : Type*} {L : Filter α}

theorem weighted_game (hm : ∀ i, 0≤m i) (n : ℕ) (s : ℝ) (k : ι → ℝ)
    (t : ℝ) (y : ι → ℝ) :
    game n s k 1 t (m*y) = game n s k m t y :=
  cost_weighted hm _ _ _

/-- Every subsequence admits a further subsequence on which the weighted
residual converges. Every such limit maximizes the game at c. The upper
bound is only required separately at each test parameter. -/
theorem extract (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : α → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) L (𝓝 V))
    (hub : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ ε>0, ∀ᶠ j in L, game n s k m t (y j) ≤ V + ε)
    (r : ℕ → α) (hr : Tendsto r atTop L) :
    ∃ (p : ℕ → ℕ) (z : ι → ℝ), StrictMono p ∧
      Tendsto (fun j => m*y (r (p j))) atTop (𝓝 z) ∧ game n s k 1 c z = V ∧
      ∀ t ∈ Ioo (-1:ℝ) 1, game n s k 1 t z ≤ game n s k 1 c z := by
  let P := price (n+1) s (-c)
  let N (i : ι) := negPrice (n+1) s c (k i)
  have hp : 0<P := price_pos (by omega) hs (YJ.flip hc)
  have hq (i) : 0<N i := by
    have h := price_pos (by omega) hs hc
    unfold N negPrice
    split
    · exact h.trans (IDE.premium hn hs hc)
    exact h
  have hb : ∀ᶠ j in atTop, m*y (r j) ∈ box P N (V+1) := by
    filter_upwards [hr.eventually (hub c hc 1 zero_lt_one)] with j hj
    apply bounded hp hq
    rw [cost_weighted hm]
    exact hj
  obtain ⟨z,_,p,hp',hz⟩ := (box_compact P N (V+1)).tendsto_subseq' hb.frequently
  have hlim (t : ℝ) :
      Tendsto (fun j => game n s k m t (y (r (p j)))) atTop (𝓝 (game n s k 1 t z)) := by
    have ht : Continuous (game n s k 1 t) := cost_continuous _ _ _
    simpa only [Function.comp_def,weighted_game hm] using (ht.tendsto z).comp hz
  have hrp := hr.comp hp'.tendsto_atTop
  have he : game n s k 1 c z = V := tendsto_nhds_unique (hlim c) (hv.comp hrp)
  refine ⟨p,z,hp',hz,he,?_⟩
  intro t ht
  rw [he]
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (hlim t) (hrp.eventually (hub t ht ε hε))

variable [L.IsCountablyGenerated]

/-- A continuous observable that vanishes at every optimizer must tend to
zero on weighted residuals satisfying the level and upper-bound tests. -/
theorem observable_limit (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hm : ∀ i, 0≤m i) (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : α → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) L (𝓝 V))
    (hub : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ ε>0, ∀ᶠ j in L, game n s k m t (y j) ≤ V + ε)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hzero : ∀ z, game n s k 1 c z = V →
      (∀ t ∈ Ioo (-1:ℝ) 1, game n s k 1 t z ≤ game n s k 1 c z) → F z = 0) :
    Tendsto (fun j => F (m*y j)) L (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun r hr => ?_
  obtain ⟨p,z,_,hz,he,ht⟩ := extract hn hs hm hc k y hv hub r hr
  refine ⟨p,?_⟩
  rw [←hzero z he ht]
  exact (hF.tendsto z).comp hz

end Planar.BCK
