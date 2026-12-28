import OKLarge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

attribute [local instance] LB.unit_prob
variable {F L : ℝ → ℝ}

def interval (F L : ℝ → ℝ) (c : ℝ) :=
  Icc (F c/F (-c)) (L (-c)/F c)

theorem inside_iff (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    Inside F L c u ↔ u∈interval F L c := by
  have hc := at_peak hs (left hs) hq hp
  simp only [Inside,interval,mem_Icc,div_le_iff₀ (fit hs hq hc).2.1,
    le_div_iff₀ (hp.2.1.trans_eq hc.2.1)]

theorem interval_left (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c) :
    aspect F L c ∈ interval F L c := by
  letI := ν_prob hs
  have hc := at_peak hs (left hs) hq hp
  obtain ⟨_,h₁,he,_⟩ := fit hs hq hc
  have h₂ := hp.2.1.trans_eq hc.2.1
  have h₃ : F c ≤ other F L c := hc.2.1.symm.trans_le (min_le_right _ _)
  obtain ⟨_,⟨_,hl⟩⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
  have h₄ := HP.quantile_pos hl hc'
  have h₅ := (sq_le_sq₀ h₂.le (Real.sqrt_nonneg _)).mpr h₃
  rw [Real.sq_sqrt (mul_pos h₁ h₄).le] at h₅
  rw [interval,aspect,hc.2.1]
  exact ⟨le_rfl,(div_le_div_iff₀ h₁ h₂).mpr (by linarith only [h₅])⟩

theorem outside (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hout : u∉interval F L c) :
    ∃ r, r < (1+2*s)/2 * FG.objective F L c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ratio s u ε < r := by
  rw [← inside_iff hs hq hp,Inside] at hout
  rcases lt_or_ge (u*F (-c)) (F c) with h|h
  · exact strict_small hs hq hp hu h
  exact strict_large hs hq hp hu ((inv_mul_lt_iff₀ hu).mpr
    (lt_of_not_ge fun hh => hout ⟨h,hh⟩))

/-- For all positive aspect ratios of the original probability trapezoids,
the optimal angular value is reached precisely on the closed interval.
Outside it there is a strict gap even for the upper limit. -/
theorem classify (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) :
    Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) ↔
      u∈Icc (F c/F (-c)) (L (-c)/F c) := by
  refine ⟨fun h => ?_,fun h => range_exact hs hq hp hu ((inside_iff hs hq hp).mpr h)⟩
  by_contra hn
  obtain ⟨r,hr,hr'⟩ := outside hs hq hp hu hn
  obtain ⟨ε,hε,hε'⟩ := (hr'.and (h.eventually_const_lt hr)).exists
  exact (lt_asymm hε hε')

theorem classify_exists (hs : 0<1+2*s) :
    ∃ F L c, QData s F L ∧ LX.Peak F L c ∧ (∀ y, LX.Peak F L y → y=c) ∧
      (interval F L c).Nonempty ∧
      ∀ u>0, (∀ᶠ ε in 𝓝[>] (0:ℝ), Law s (lawFn s u (chooseγ s u ε)) ∧
        V.errorV s (lawFn s u (chooseγ s u ε)) = ε) ∧
        (Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) ↔
          u∈interval F L c) ∧ (u∉interval F L c →
          ∃ r, r < (1+2*s)/2 * FG.objective F L c ∧
            ∀ᶠ ε in 𝓝[>] (0:ℝ), ratio s u ε < r) := by
  obtain ⟨F,L,hq,c,hp,hu⟩ := QData_exists hs
  refine ⟨F,L,c,hq,hp,hu,⟨_,interval_left hs hq hp⟩,?_⟩
  intro u h
  refine ⟨?_,classify hs hq hp h,outside hs hq hp h⟩
  filter_upwards [under_budget hs h] with ε he
  exact ⟨(normalized hs h he.2.1.le).1,he.2.2.2⟩

end Planar.OK
