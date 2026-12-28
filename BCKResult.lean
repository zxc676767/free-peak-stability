import BCKLimit
import BCJResult

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Planar.BCK
open BCL BCS BCT
variable {n : ℕ} {s c V : ℝ} {ι : Type*} [Fintype ι] {m : ι → ℝ}
  {α : Type*} {L : Filter α}

theorem weighted_slope (hm : ∀ i, 0≤m i) (n : ℕ) (s : ℝ) (k : ι → ℝ)
    (c : ℝ) (y : ι → ℝ) :
    BCJ.slope n s k 1 c (m*y) = BCJ.slope n s k m c y :=
  cost_weighted hm _ _ _

/-- Testing each parameter separately suffices. No positive lower bound
on the facet weights is needed. -/
theorem pointwise [L.IsCountablyGenerated] (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : α → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) L (𝓝 V))
    (hub : ∀ t ∈ Ioo (-1:ℝ) 1, ∀ ε>0, ∀ᶠ j in L, game n s k m t (y j) ≤ V + ε) :
    Tendsto (fun j => BCJ.slope n s k m c (y j)) L (𝓝 0) := by
  have hl := observable_limit hn hs hm hc k y hv hub (BCJ.slope n s k 1 c)
    (cost_continuous _ _ _) (fun z _ hz =>
      (BCJ.stationary hn hs (m:=1) (fun _ => zero_le_one) hc k z).mp hz)
  simpa only [weighted_slope hm] using hl

theorem slope_limit (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : ℕ → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) atTop (𝓝 V))
    (hub : ∀ ε>0, ∀ᶠ j in atTop, ∀ t ∈ Ioo (-1:ℝ) 1, game n s k m t (y j) ≤ V + ε) :
    Tendsto (fun j => BCJ.slope n s k m c (y j)) atTop (𝓝 0) :=
  pointwise hn hs hm hc k y hv fun t ht ε hε => (hub ε hε).mono fun _ hj => hj t ht

theorem uniform_support (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k y : ι → ℝ) {t : ℝ} (ht : t∈Ioo (-1:ℝ) 1) :
    game n s k m t y ≤ game n s k m c y + 2*|BCJ.slope n s k m c y| := by
  have hb : |t-c| ≤ (2:ℝ) := abs_le.mpr
    ⟨by linarith only [ht.1,hc.2],by linarith only [ht.2,hc.1]⟩
  refine (BCJ.support hn hs hm hc ht k y).trans (add_le_add le_rfl ?_)
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem upper (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : α → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) L (𝓝 V))
    (hl : Tendsto (fun j => BCJ.slope n s k m c (y j)) L (𝓝 0)) :
    ∀ ε>0, ∀ᶠ j in L, ∀ t ∈ Ioo (-1:ℝ) 1, game n s k m t (y j) ≤ V + ε := by
  have h := hv.add (hl.abs.const_mul 2)
  rw [abs_zero,mul_zero,add_zero] at h
  intro ε hε
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right V hε)] with j hj
  exact fun _ ht => (uniform_support hn hs hm hc k (y j) ht).trans hj.le

/-- Given convergence at the candidate maximizer, asymptotic uniform
optimality is equivalent to vanishing of the explicit scalar slope. -/
theorem slope_iff (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hm : ∀ i, 0≤m i)
    (hc : c∈Ioo (-1:ℝ) 1) (k : ι → ℝ) (y : ℕ → ι → ℝ)
    (hv : Tendsto (fun j => game n s k m c (y j)) atTop (𝓝 V)) :
    (∀ ε>0, ∀ᶠ j in atTop, ∀ t ∈ Ioo (-1:ℝ) 1, game n s k m t (y j) ≤ V + ε) ↔
    Tendsto (fun j => BCJ.slope n s k m c (y j)) atTop (𝓝 0) :=
  ⟨slope_limit hn hs hm hc k y hv,upper hn hs hm hc k y hv⟩

end Planar.BCK
