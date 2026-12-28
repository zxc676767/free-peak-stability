import OKTrapezoid


noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {f : E → ℝ} {v : E} {e ρ : ℝ}

variable {F L : ℝ → ℝ} {g : E → ℝ} {ε : ℝ}

theorem Placed.trap (h : Placed s u γ v f) (hu : 0<u) (hg : 0≤γ) :
    Trapezoidal s f := by
  refine ⟨u,hu,γ,hg,v,f,h,LinearEquiv.refl ℝ E,0,?_⟩
  ext x
  simp [JI.imageDensity,JI.scale,JI.back]

theorem Trapezoidal.nn (h : Trapezoidal s g) (hs : 0<1+2*s) : 0≤V.errorV s g := by
  obtain ⟨u,hu,γ,hg,v,f,hpl,A,z,rfl⟩ := h
  have he : V.errorV s (JI.imageDensity A z f)=V.errorV s f := by
    rw [V.errorV,(JI.preserved A z hpl.law).2]
    rfl
  rw [he,hpl.gap hs hu hg,gap,LB.exact_gap hs hu hg]
  exact sq_nonneg _

theorem trap_budget (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hr : sharp s F L c < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ g, Trapezoidal s g → V.errorV s g≤ε →
      FP.dist s g ≤ r*Real.sqrt ε := by
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (trap_upper hs hq hp hr)
  have hp' := (positive hs hp).trans hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε hε
  intro g hg he
  rcases (hg.nn hs).eq_or_lt with hx|hx
  · rw [(FS.zero_free hg.law (by decide) (adm hs)).mpr hx.symm]
    positivity
  have hh := h (show V.errorV s g∈Ioo 0 δ from ⟨hx,he.trans_lt hε⟩) g hg rfl
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr hx)).mp hh).le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hp'.le)

def trapValues (s ε : ℝ) := {w : ℝ | ∃ g, Trapezoidal s g ∧ V.errorV s g≤ε ∧ FP.dist s g=w}
def trapModulus (s ε : ℝ) := sSup (trapValues s ε)

theorem trap_limit (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    Tendsto (fun ε => trapModulus s ε / Real.sqrt ε) (𝓝[>] 0) (𝓝 (sharp s F L c)) := by
  let u := aspect F L c
  have hu : 0<u := (fit hs hq (at_peak hs (left hs) hq hp)).1
  have h₀ := (optimal_law hs hq hp).2
  have member : ∀ᶠ ε in 𝓝[>] 0,
      FP.dist s (lawFn s u (chooseγ s u ε)) ∈ trapValues s ε := by
    filter_upwards [under_budget hs hu] with ε he
    exact ⟨_,(anchored hs hu he.2.1.le).trap hu he.2.1.le,he.2.2.2.le,rfl⟩
  have hsup (a : ℝ) (ha : sharp s F L c < a) : ∀ᶠ ε in 𝓝[>] 0,
      a*Real.sqrt ε ∈ upperBounds (trapValues s ε) := by
    filter_upwards [trap_budget hs hq hp ha] with ε h
    rintro _ ⟨g,hg,he,rfl⟩
    exact h g hg he
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    filter_upwards [h₀.eventually_const_lt hr,member,hsup _ (lt_add_one (sharp s F L c))]
      with ε he hm hb
    exact he.trans_le (div_le_div_of_nonneg_right (le_csSup ⟨_,hb⟩ hm) (Real.sqrt_nonneg _))
  intro r hr
  obtain ⟨a,ha,ha'⟩ := exists_between hr
  filter_upwards [member,hsup a ha,self_mem_nhdsWithin] with ε hm hb hε
  exact lt_of_le_of_lt ((div_le_iff₀ (Real.sqrt_pos.mpr (show 0<ε from hε))).mpr
    (csSup_le ⟨_,hm⟩ hb)) ha'

end Planar.OK
