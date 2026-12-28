import PDTrial
import NCResult
import OKTrapBest
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PW
open Dimension ND JS
variable {s c C u v b : ℝ} {B L : ℝ → ℝ}
  {F : ℕ → Space 2 → ℝ} {ε : ℕ → ℝ}

/-- Each vanishing-deficit sequence admits a subsequence with the
specified upper coefficient, without any uniform rates of extraction. -/
def Sequential (s C : ℝ) :=
  ∀ F : ℕ → Space 2 → ℝ, Tendsto F atTop (near 2 s) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ PD.Upper s (F ∘ k) C

theorem Sequential.pointwise (h : Sequential s C) (hb : C<b) :
    ∀ᶠ f in near 2 s, FP.dist s f/Real.sqrt (V.errorV s f)<b := by
  rw [near_iff]
  by_contra! hbad
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0<e j := by unfold e; positivity
  choose G hG hg hh using fun j => hbad (e j) (he j)
  have ht : Tendsto G atTop (near 2 s) := by
    apply tendsto_iff_forall_eventually_mem.mpr
    intro A hA
    obtain ⟨ρ,hρ,ha⟩ := near_iff.mp (show ∀ᶠ f in near 2 s, f∈A from hA)
    have hr : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hr.eventually_lt_const hρ] with j hj
    exact ha _ (hG j) ⟨(hg j).1,(hg j).2.trans hj⟩
  obtain ⟨k,_,hk⟩ := h G ht
  obtain ⟨j,hj⟩ := (hk b hb).exists
  exact not_lt_of_ge (hh (k j)) hj

theorem Sequential.above (h : Sequential s C) (hs : 0<1+((2:ℕ):ℝ)*s) (hc : 0<C) :
    NC.Above (NC.normalized (FP.modulus 2 s)) C := by
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨ρ,hρ,hA⟩ := near_iff.mp (h.pointwise ha)
  obtain ⟨g,hg,_,he,_⟩ := (BL.endpoints (n:=2) (by decide) hs one_pos).2
  have hg' : V.errorV s g=0 := sub_eq_zero.mpr ((hg.var_sharp (by decide) hs).2.mpr he).symm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with ε hε hε'
  have ht : 0<ε := hε
  change FP.modulus 2 s ε / Real.sqrt ε < b
  apply lt_of_le_of_lt _ hab
  rw [div_le_iff₀ (Real.sqrt_pos.mpr ht)]
  unfold FP.modulus
  refine csSup_le ?_ ?_
  · exact ⟨_,g,hg,hg'.le.trans ht.le,rfl⟩
  rintro _ ⟨f,hf,hv,rfl⟩
  have hp := hc.trans ha
  rcases (sub_nonneg.mpr (hf.var_sharp (by decide) hs).1 : 0≤V.errorV s f).eq_or_lt with h₀|h₀
  · rw [(FS.zero_free hf (by decide) hs).mpr h₀.symm]
    positivity
  have hj := hA f hf ⟨h₀,hv.trans_lt hε'⟩
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr h₀)).mp hj).le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hp.le)

theorem Sequential.ceiling (h : Sequential s C) (hs : 0<1+((2:ℕ):ℝ)*s)
    (hc : 0<C) (hr : Roots 2 s u v) : NC.ceiling 2 s u v ≤ C :=
  (NC.bounds le_rfl hs hr).2.2.2.2.1 C (h.above hs hc)

end Planar.PW