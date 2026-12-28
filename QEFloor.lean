import QEBudget
import QENormalized
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.QE
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L : ℝ}
  {F : Dir (m+2) → ℝ} {δ : ℕ → ℝ}

theorem all_budgets (h : OP.Aligned K S T H δ F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hb : 0<b) (hb' : b<QC.best K F/volume.real K)
    (hL : 0<L) (hL' : relaxed K F < L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), probe (m+2) s * (b*PC.window s)/Real.sqrt L ≤
      FP.modulus (m+2) s ε / Real.sqrt ε := by
  by_contra hbad
  have bad := (not_eventually.mp hbad).mono (fun _ h' => lt_of_not_ge h')
  have hn : 0<m+2 := by omega
  obtain ⟨R,A,hr,hq,hf⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  let c := probe (m+2) s * (b*PC.window s)
  have he : ∀ᶠ j in atTop, ∃ t∈Ioc 0 (OQ.shrink j),
      FP.dist s (A j t)<c*(t*OQ.shrink j) := by
    filter_upwards [hf,hq.eventually_lt_const hL'] with j hj hv
    exact select_bad hn hs (OQ.shrink_in j).1 hL (fun t ht => (hj.1 t ht).1) hj.2 hv bad
  have hall : ∀ j, ∃ t∈Ioc 0 (OQ.shrink j),
      ((∃ u∈Ioc 0 (OQ.shrink j), FP.dist s (A j u)<c*(u*OQ.shrink j)) →
        FP.dist s (A j t)<c*(t*OQ.shrink j)) := by
    intro j
    by_cases ht : ∃ u∈Ioc 0 (OQ.shrink j), FP.dist s (A j u)<c*(u*OQ.shrink j)
    · obtain ⟨u,hu,hv⟩ := ht
      exact ⟨u,hu,fun _ => hv⟩
    exact ⟨_,right_mem_Ioc.mpr (OQ.shrink_in j).1,fun ha => (ht ha).elim⟩
  choose t ht ht' using hall
  have ht₀ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds OQ.shrink_lim
    (fun j => (ht j).1.le) (fun j => (ht j).2)
  have hv : volRadius K^(m+2)=volume.real K := by
    rw [volRadius,one_div,Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']
  have hlo := lower (G:=fun j => A j (t j)) h.body h.center h.square hb
    (by rw [hv];exact hb') hr (fun j => (OQ.shrink_in j).1) OQ.shrink_lim
    (fun j => (ht j).1) ht₀ hs (hf.mono fun j hj =>
      ⟨(hj.1 _ (ht j).1).1,(hj.1 _ (ht j).1).2.1⟩)
  obtain ⟨j,hj,hj'⟩ := (he.and hlo).exists
  exact not_le_of_gt (ht' j hj) hj'

/-- A bound on the unrestricted lower coefficient, simultaneously
for every positive-energy aligned trace. -/
theorem modulus_lower (h : OP.Aligned K S T H δ F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hi : PC.Nonaffine K F) :
    let C := probe (m+2) s * (QC.best K F / volume.real K * PC.window s) /
      Real.sqrt (relaxed K F)
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  have hn : 0<m+2 := by omega
  have hE := (PC.energy_iff h).mpr hi
  have hE' := Real.sqrt_pos.mpr hE
  have hp : 0<QC.best K F / volume.real K := by
    obtain ⟨R,l,G,hr,hl,hl',hG,_⟩ :=
      OU.realize_diagonal h OQ.shrink_in OQ.shrink_lim hs (L:=fun _ => 1) (fun _ => one_pos)
    exact div_pos (best_pos h.body h.center h.square hi hr (fun j => (OQ.shrink_in j).1)
      OQ.shrink_lim (fun j => (hl j).1) hl' hG) h.body.pos
  refine ⟨div_pos (mul_pos (probe_pos hn hs) (mul_pos hp (PC.window_pos s))) hE',?_⟩
  obtain ⟨C,_,hc⟩ := LU.global_modulus hn hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] (QC.best K F / volume.real K))
      (𝓝 (QC.best K F / volume.real K)) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (((hb.mul_const (PC.window s)).const_mul (probe (m+2) s)).div_const _) ?_
  filter_upwards [hb.eventually_const_lt hp,self_mem_nhdsWithin] with b hb' hb₁
  have hL : Tendsto (fun L : ℝ => L) (𝓝[>] (relaxed K F)) (𝓝 (relaxed K F)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((tendsto_const_nhds (x:=probe (m+2) s*(b*PC.window s))).div
    hL.sqrt hE'.ne') ?_
  filter_upwards [self_mem_nhdsWithin] with L hL'
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (all_budgets h hs hb' hb₁ (hE.trans hL') hL')

end Planar.QE
