import XUIntegrated
import QEFloor
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XV
open PC
open Dimension ND NP OR HG BL Ref
variable {n m : ℕ} {A B K D U V : Set (Space n)} {z p q : Space n}
  {f g : Space n → ℝ} {a b r R l B₀ t u v τ s c e M₀ : ℝ}
  {ι : Type} {L : ι → Dual n} {h w : ι → ℝ} {i : ι}

open NJ OQ OX
variable {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {d l a₀ b₀ : ℕ → ℝ} {E : ℝ} {R₀ : ℕ → Trial m}
  {F : Dir (m+2) → ℝ}

def rate (n : ℕ) (s : ℝ) := XT.spread n s/(2*FG.J n s 0)

theorem rate_pos (hn : 0<n) (hs : 0<1+(n:ℝ)*s) : 0<rate n s :=
  div_pos (XT.spread_pos hn hs) (mul_pos two_pos (FG.J_pos hs))

theorem normalized_lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hi : PC.Nonaffine Y F)
    (hr : Recovery Y 0 2 F E d R₀) (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R₀ j).A (R₀ j).B + l j • ((2:ℝ) • (R₀ j).B))
    (hE : 0<E) (he : Tendsto (fun j => Planar.V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E)) :
    0 < (QC.best Y F / volume.real Y * rate (m+2) s) / Real.sqrt E ∧
    (QC.best Y F / volume.real Y * rate (m+2) s) / Real.sqrt E ≤
      liminf (fun j => FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j))) atTop := by
  have hn : 0<m+2 := by omega
  have hp := div_pos (QE.best_pos hk hz hf hi hr hd hd' hl hl' hG) hk.pos
  have hw := rate_pos hn hs
  have hs' := Real.sqrt_pos.mpr hE
  refine ⟨div_pos (mul_pos hp hw) hs',?_⟩
  obtain ⟨C,_,hc⟩ := LU.global_dist hn hs
  have he' : ∀ᶠ j in atTop, 0<Planar.V.errorV s (G j) := by
    filter_upwards [he.eventually_const_lt hE] with j hj
    exact lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  have hu : ∀ᶠ j in atTop, FP.dist s (G j)/Real.sqrt (Planar.V.errorV s (G j)) ≤ C := by
    filter_upwards [hG,he'] with j hj hj'
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hj')).mpr (hc _ hj.1)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] (QC.best Y F / volume.real Y))
      (𝓝 (QC.best Y F / volume.real Y)) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((hb.mul_const (rate (m+2) s)).div_const _) ?_
  filter_upwards [hb.eventually_const_lt hp,self_mem_nhdsWithin] with b hb₁ hb₂
  have hlo := XU.lower hk hz hf hb₁ hb₂ hr hd hd' hl hl' hs hG
  rw [show b*XT.spread (m+2) s/(2*FG.J (m+2) s 0)=b*rate (m+2) s by rw [rate,mul_div_assoc]] at hlo
  apply le_of_forall_lt_imp_le_of_dense
  intro r hlt
  have hv₁ := tendsto_const_nhds (x:=(b * rate (m+2) s)) |>.div he.sqrt hs'.ne'
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge ?_
  filter_upwards [hlo,hv₁.eventually_const_lt hlt,he'] with j hj hr' hj'
  refine hr'.le.trans ?_
  simp only [Pi.div_apply]
  rw [Real.sqrt_div (le_of_lt hj'), Real.sqrt_sq (mul_pos (hl j) (hd j)).le,
    div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right hj (Real.sqrt_nonneg _)

end Planar.XV

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.XV
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L : ℝ}
  {F : Dir (m+2) → ℝ} {δ : ℕ → ℝ}

theorem all_budgets (h : OP.Aligned K S T H δ F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hb : 0<b) (hb' : b<QC.best K F/volume.real K)
    (hL : 0<L) (hL' : relaxed K F < L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (b * rate (m+2) s)/Real.sqrt L ≤
      FP.modulus (m+2) s ε / Real.sqrt ε := by
  by_contra hbad
  have bad := (not_eventually.mp hbad).mono (fun _ h' => lt_of_not_ge h')
  have hn : 0<m+2 := by omega
  obtain ⟨R,A,hr,hq,hf⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  let c := (b * rate (m+2) s)
  have he : ∀ᶠ j in atTop, ∃ t∈Ioc 0 (OQ.shrink j),
      FP.dist s (A j t)<c*(t*OQ.shrink j) := by
    filter_upwards [hf,hq.eventually_lt_const hL'] with j hj hv
    exact QE.select_bad hn hs (OQ.shrink_in j).1 hL (fun t ht => (hj.1 t ht).1) hj.2 hv bad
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
  have hlo := XU.lower (G:=fun j => A j (t j)) h.body h.center h.square hb
    hb' hr (fun j => (OQ.shrink_in j).1) OQ.shrink_lim
    (fun j => (ht j).1) ht₀ hs (hf.mono fun j hj =>
      ⟨(hj.1 _ (ht j).1).1,(hj.1 _ (ht j).1).2.1⟩)
  rw [show b*XT.spread (m+2) s/(2*FG.J (m+2) s 0)=b*rate (m+2) s by rw [rate,mul_div_assoc]] at hlo
  obtain ⟨j,hj,hj'⟩ := (he.and hlo).exists
  exact not_le_of_gt (ht' j hj) hj'

/-- A bound on the unrestricted lower coefficient, simultaneously
for every positive-energy aligned trace. -/
theorem modulus_lower (h : OP.Aligned K S T H δ F)
    (hs : 0<1+((m+2:ℕ):ℝ)*s) (hi : PC.Nonaffine K F) :
    let C := (QC.best K F / volume.real K * rate (m+2) s) /
      Real.sqrt (relaxed K F)
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  have hn : 0<m+2 := by omega
  have hE := (PC.energy_iff h).mpr hi
  have hE' := Real.sqrt_pos.mpr hE
  have hp : 0<QC.best K F / volume.real K := by
    obtain ⟨R,l,G,hr,hl,hl',hG,_⟩ :=
      OU.realize_diagonal h OQ.shrink_in OQ.shrink_lim hs (L:=fun _ => 1) (fun _ => one_pos)
    exact div_pos (QE.best_pos h.body h.center h.square hi hr (fun j => (OQ.shrink_in j).1)
      OQ.shrink_lim (fun j => (hl j).1) hl' hG) h.body.pos
  refine ⟨div_pos (mul_pos hp (rate_pos hn hs)) hE',?_⟩
  obtain ⟨C,_,hc⟩ := LU.global_modulus hn hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] (QC.best K F / volume.real K))
      (𝓝 (QC.best K F / volume.real K)) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((hb.mul_const (rate (m+2) s)).div_const _) ?_
  filter_upwards [hb.eventually_const_lt hp,self_mem_nhdsWithin] with b hb' hb₁
  have hL : Tendsto (fun L : ℝ => L) (𝓝[>] (relaxed K F)) (𝓝 (relaxed K F)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((tendsto_const_nhds (x:=b*rate (m+2) s)).div
    hL.sqrt hE'.ne') ?_
  filter_upwards [self_mem_nhdsWithin] with L hL'
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (all_budgets h hs hb' hb₁ (hE.trans hL') hL')

end Planar.XV
