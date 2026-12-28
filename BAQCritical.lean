import BAQGlobal
import FSEnvelope

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BAQ
open Dimension ND NP NJ JS OR IGH
variable {m : ℕ} {s a b M : ℝ} {K : Set (Space (m+2))} {F : Dir (m+2) → ℝ}
  {x : Space (m+2)} {G : ℕ → Space (m+2) → ℝ}

theorem local_bound (hs : 0<1+((m+2:ℕ):ℝ)*s) (hb : 0≤b)
    (h : ∀ᶠ f in near (m+2) s, FP.dist s f / Real.sqrt (V.errorV s f) ≤ b) :
    upper m s ≤ b := by
  obtain ⟨ρ,hρ,hA⟩ := near_iff.mp h
  obtain ⟨B,hB,hL⟩ := HI.sharp_lower (by omega) hs
  have hn : ∀ᶠ ε in 𝓝[>] (0:ℝ), B ≤ FP.modulus (m+2) s ε / Real.sqrt ε :=
    (hL.and eventually_mem_nhdsWithin).mono fun ε he =>
      (le_div_iff₀ (Real.sqrt_pos.mpr he.2)).mpr he.1
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hn) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with ε hε hε'
  have ht : 0<ε := hε
  rw [div_le_iff₀ (Real.sqrt_pos.mpr ht)]
  refine Real.sSup_le ?_ (mul_nonneg hb (Real.sqrt_nonneg _))
  rintro _ ⟨f,hf,hv,rfl⟩
  rcases (sub_nonneg.mpr (hf.var_sharp (by omega) hs).1 : 0≤V.errorV s f).eq_or_lt with h₀|h₀
  · rw [(FS.zero_free hf (by omega) hs).mpr h₀.symm]
    exact mul_nonneg hb (Real.sqrt_nonneg _)
  have hj := hA f hf ⟨h₀,hv.trans_lt hε'⟩
  exact ((div_le_iff₀ (Real.sqrt_pos.mpr h₀)).mp hj).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hb)

theorem upper_local (hs : 0<1+((m+2:ℕ):ℝ)*s) (hb : upper m s<b) :
    ∀ᶠ f in near (m+2) s, FP.dist s f / Real.sqrt (V.errorV s f)<b := by
  obtain ⟨C,_,hc⟩ := LU.global_modulus (by omega) hs
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus (m+2) s ε / Real.sqrt ε ≤ C :=
    eventually_mem_nhdsWithin.mono fun ε he =>
      (div_le_iff₀ (Real.sqrt_pos.mpr he)).mpr (hc _ (show 0<ε from he).le)
  have hr := eventually_lt_of_limsup_lt hb (isBoundedUnder_of_eventually_le hu)
  obtain ⟨ρ,hρ,hA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  refine near_iff.mpr ⟨ρ,hρ,fun f hf he => ?_⟩
  exact (div_le_div_of_nonneg_right (HB.modulus_le (by omega) hs hf (le_refl (V.errorV s f)))
    (Real.sqrt_nonneg _)).trans_lt (hA he)

/-- Select actual inputs tending to the global upper coefficient. Neither
attainment of the density supremum nor saturated budgets are assumed. -/
theorem critical (hs : 0<1+((m+2:ℕ):ℝ)*s) :
    ∃ G : ℕ → Space (m+2) → ℝ, Tendsto G atTop (near (m+2) s) ∧
      Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop (𝓝 (upper m s)) := by
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0<e j := by unfold e; positivity
  have hr : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos := (range hs).1.trans_le (range hs).2
  have hex (j) : ∃ f : Space (m+2) → ℝ, Law s f ∧ V.errorV s f ∈ Ioo 0 (e j) ∧
      upper m s-e j < FP.dist s f/Real.sqrt (V.errorV s f) := by
    by_contra! hh
    apply not_le_of_gt (max_lt (sub_lt_self (upper m s) (he j)) hpos)
    apply local_bound hs (le_max_right _ _)
    exact near_iff.mpr ⟨e j,he j,fun f hf hv => (hh f hf hv).trans (le_max_left _ _)⟩
  choose G hG hg hh using hex
  have ht : Tendsto G atTop (near (m+2) s) := by
    apply tendsto_iff_forall_eventually_mem.mpr
    intro A hA
    obtain ⟨ρ,hρ,ha⟩ := near_iff.mp (show ∀ᶠ f in near (m+2) s, f∈A from hA)
    filter_upwards [hr.eventually_lt_const hρ] with j hj
    exact ha _ (hG j) ⟨(hg j).1,(hg j).2.trans hj⟩
  refine ⟨G,ht,tendsto_order.2 ⟨?_,fun b hb => ht.eventually (upper_local hs hb)⟩⟩
  intro b hb
  filter_upwards [hr.eventually_lt_const (sub_pos.mpr hb)] with j hj
  exact lt_trans (lt_sub_comm.mp hj) (hh j)

end Planar.BAQ
