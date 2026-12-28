import YGDiagonal

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- Every fixed lower coefficient and every fixed energy ceiling above
the relaxed energy control all sufficiently small budgets. -/
theorem all_budgets (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hdist : Lower s K F (relaxed K F))
    (hb : b<YJ.joint s K F/(2*volume.real K)) (hL : 0<L) (hL' : relaxed K F<L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), b/Real.sqrt L ≤ FP.modulus (m+2) s ε/Real.sqrt ε := by
  by_contra hbad
  have bad := (not_eventually.mp hbad).mono (fun _ h' => lt_of_not_ge h')
  obtain ⟨R,A,hr,hq,hf⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  have hd := fun j => (OQ.shrink_in j).1
  obtain ⟨l,hl,hl',he,hu⟩ := bad_diagonal (A:=A) (by omega) hs hd OQ.shrink_lim
    (hf.mono fun _ hj => ⟨fun _ ht => (hj.1 _ ht).1,hj.2⟩) hq hL hL' bad
  have hlo := hdist (G:=fun j => A j (l j)) hr hd OQ.shrink_lim
    (fun j => (hl j).1) hl' (hf.mono fun j hj =>
      ⟨(hj.1 _ (hl j).1).1,(hj.1 _ (hl j).1).2.1⟩) he b hb
  obtain ⟨j,h₁,h₂⟩ := (hlo.and hu).exists
  exact not_lt.mpr h₁ h₂

theorem joint_pos (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) : 0<YJ.joint s K F := by
  obtain ⟨R,_,hr,_⟩ := OU.realize h OQ.shrink_in OQ.shrink_lim hs
  have hm := ZT.recovery_motion h.body h.center h.square hr
    (fun j => (OQ.shrink_in j).1) OQ.shrink_lim
  exact (mul_pos (hm.positive.mpr hi) (YH.price_pos hm.pos hs YJ.zero_mem)).trans_le
    (YJ.joint_lower hm hs)

/-- The unrestricted lower coefficient needs only a lower limit along
the energy-normalized diagonals. -/
theorem modulus_of_lower (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) (hdist : Lower s K F (relaxed K F)) :
    let C := (YJ.joint s K F/(2*volume.real K))/Real.sqrt (relaxed K F)
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) := by
  have hE := (PC.energy_iff h).mpr hi
  have hE' := Real.sqrt_pos.mpr hE
  have hp := div_pos (joint_pos h hs hi) (mul_pos two_pos h.body.pos)
  refine ⟨div_pos hp hE',?_⟩
  obtain ⟨C,_,hc⟩ := LU.global_modulus (by omega) hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  let D := YJ.joint s K F/(2*volume.real K)
  have hb : Tendsto (fun b : ℝ => b) (𝓝[<] D) (𝓝 D) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (hb.div_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb'
  have hL : Tendsto (fun L : ℝ => L) (𝓝[>] (relaxed K F)) (𝓝 (relaxed K F)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ((tendsto_const_nhds (x:=b)).div hL.sqrt hE'.ne') ?_
  filter_upwards [self_mem_nhdsWithin] with L hL'
  exact le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (all_budgets h hs hdist hb' (hE.trans hL') hL')

theorem modulus_lower (h : OP.Aligned K S T H δ F) (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hi : PC.Nonaffine K F) (hdist : Matches s K F (relaxed K F)) :
    let C := (YJ.joint s K F/(2*volume.real K))/Real.sqrt (relaxed K F)
    0<C ∧ C≤liminf (fun ε => FP.modulus (m+2) s ε/Real.sqrt ε) (𝓝[>] (0:ℝ)) :=
  modulus_of_lower h hs hi hdist.lower

end Planar.YG
