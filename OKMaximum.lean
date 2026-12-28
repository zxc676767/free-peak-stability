import OKSeparation

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}

def gain (s u : ℝ) := limsup (direct s u) (𝓝[>] (0:ℝ))

theorem gain_lt (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hout : u∉interval F L c) :
    gain s u < (1+2*s)/2 * FG.objective F L c := by
  obtain ⟨r,hr,hr'⟩ := direct_outside hs hq hp hu hout
  have hnn : ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 ≤ direct s u γ := by
    filter_upwards [self_mem_nhdsWithin] with γ hg
    have hf := (normalized hs hu (show 0<γ from hg).le).1
    exact div_nonneg (FP.bounds hf (by decide) (adm hs)).1 (Real.sqrt_nonneg _)
  exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hnn)
    (hr'.mono fun _ h => h.le)).trans_lt hr

theorem gain_eq (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) :
    gain s u = (1+2*s)/2 * FG.objective F L c ↔ u∈interval F L c := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => (gain_lt hs hq hp hu hn).ne h
  intro h
  exact ((direct_classify hs hq hp hu).mpr h).limsup_eq

/-- First vary the deficit at a fixed aspect, then optimize the limiting
upper coefficient. The maximum is an attained value. -/
theorem maximum (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    IsGreatest (gain s '' Ioi (0:ℝ)) ((1+2*s)/2 * FG.objective F L c) ∧
      ∀ u>0, IsMaxOn (gain s) (Ioi (0:ℝ)) u ↔ u∈Icc (F c/F (-c)) (L (-c)/F c) := by
  have hi := interval_left hs hq hp
  have hu := (fit hs hq (at_peak hs (left hs) hq hp)).1
  have h₀ := (gain_eq hs hq hp hu).mpr hi
  have h₁ (u : ℝ) (hu : 0<u) : gain s u ≤ (1+2*s)/2 * FG.objective F L c := by
    by_cases hx : u∈interval F L c
    · exact ((gain_eq hs hq hp hu).mpr hx).le
    exact (gain_lt hs hq hp hu hx).le
  refine ⟨⟨⟨_,hu,h₀⟩,?_⟩,?_⟩
  · rintro _ ⟨u,h,rfl⟩
    exact h₁ _ h
  intro u h
  rw [← show u∈interval F L c ↔ u∈Icc (F c/F (-c)) (L (-c)/F c) from Iff.rfl,
    ← gain_eq hs hq hp h]
  exact ⟨fun he => le_antisymm (h₁ _ h) (h₀.symm.trans_le (he (show aspect F L c∈Ioi 0 from hu))),
    fun he _ hx => (h₁ _ hx).trans_eq he.symm⟩

end Planar.OK
