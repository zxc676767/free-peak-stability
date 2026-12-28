import BDIBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDK
open Dimension NI
variable {n : ℕ} {ι : Type} [Fintype ι]
  {l : ι → Space (n+1) →L[ℝ] ℝ} {h b μ : ι → ℝ}
  {p : Space (n+1)} {L : ℝ}

omit [Fintype ι] in
theorem proper (hp : ∀ i, l i p<b i) (hf : ∀ i, Facet l b i) (h : ι → ℝ) :
    NN.Proper l h := by
  intro i
  obtain ⟨x,hx,_⟩ := hf i
  by_cases he : b i=h i
  · exact ⟨p,(hp i).ne.trans_eq he⟩
  exact ⟨x,hx.trans_ne he⟩

theorem cont (hk : IsCompact (cell l b)) (hp : ∀ i, l i p<b i) (hf : ∀ i, Facet l b i) :
    Continuous (fun h => volume.real (cell l h)) := by
  have hc := compact_any hk hp
  apply continuous_iff_continuousAt.mpr
  intro h
  have hh (d : ι → ℝ) :
      Tendsto (fun t => volume.real (cell l (h+t • d))) (𝓝[>] (0:ℝ))
        (𝓝 (volume.real (cell l h))) := by
    by_cases hz : volume.real (cell l h)=0
    · rw [hz]
      exact NN.null_limit hk hp hz d
    obtain ⟨q,hq⟩ := NN.exists_strict (hc h) (proper hp hf h) hz
    exact NN.perturb (hc h) hq d
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
      ((hh (fun _ => -1)).eventually_const_lt hr)).exists
    have ht' : 0<t := ht
    have hn : ∀ᶠ g in 𝓝 h, ∀ i, h i+t*(-1)<g i :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.tendsto.eventually_const_lt
        (show h i+t*(-1)<h i by linarith only [ht'])
    filter_upwards [hn] with g hg
    exact he.trans_le (measureReal_mono (NI.mono fun i => (hg i).le) (hc g).measure_lt_top.ne)
  intro r hr
  obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
    ((hh (fun _ => 1)).eventually_lt_const hr)).exists
  have ht' : 0<t := ht
  have hn : ∀ᶠ g in 𝓝 h, ∀ i, g i<h i+t*1 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.tendsto.eventually_lt_const
      (show h i<h i+t*1 by linarith only [ht'])
  filter_upwards [hn] with g hg
  exact lt_of_le_of_lt (measureReal_mono (NI.mono fun i => (hg i).le)
    (hc (h+t • (fun _ : ι => (1:ℝ)))).measure_lt_top.ne) he

end Planar.BDK
