import OKClassify

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}

def gap (s u γ : ℝ) := V.errorV s (lawFn s u γ)
def direct (s u γ : ℝ) := FP.dist s (lawFn s u γ) / Real.sqrt (gap s u γ)

theorem gap_tends (hs : 0<1+2*s) (hu : 0<u) :
    Tendsto (gap s u) (𝓝[>] 0) (𝓝[>] 0) := by
  have hv := vol_pos hu
  have h : ContinuousAt (fun γ => ((γ/V₀ u)/(2+(1+2*s)*(γ/V₀ u)))^2) 0 := by
    apply ContinuousAt.pow
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h₁ : Tendsto (fun γ => ((γ/V₀ u)/(2+(1+2*s)*(γ/V₀ u)))^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine tendsto_nhdsWithin_iff.mpr ⟨h₁.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with γ hg
    exact (LB.exact_gap hs hu (show 0<γ from hg).le).symm
  filter_upwards [self_mem_nhdsWithin] with γ hg
  have hp : 0<γ := hg
  rw [gap,LB.exact_gap hs hu hp.le,mem_Ioi]
  positivity

theorem direct_eq (hs : 0<1+2*s) (hu : 0<u) (hg : 0<γ) :
    direct s u γ = ratio s u (gap s u γ) := by
  have hv := vol_pos hu
  have he : chooseγ s u (gap s u γ) = γ := by
    rw [chooseγ,gap,LB.exact_gap hs hu hg.le,HB.adjust,Real.sqrt_sq (by positivity)]
    norm_num
    field_simp
    ring
  rw [direct,ratio,he]

theorem direct_iff (hs : 0<1+2*s) (hu : 0<u) :
    Tendsto (direct s u) (𝓝[>] 0) (𝓝 r) ↔
      Tendsto (ratio s u) (𝓝[>] 0) (𝓝 r) := by
  constructor
  · intro h
    refine (h.comp (choose_limit hs hu)).congr' ?_
    filter_upwards [under_budget hs hu] with ε he
    simp only [Function.comp_apply,direct,gap,he.2.2.2,ratio]
  intro h
  refine (h.comp (gap_tends hs hu)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hg
  exact (direct_eq hs hu hg).symm

theorem direct_classify (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) :
    Tendsto (direct s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) ↔
      u∈Icc (F c/F (-c)) (L (-c)/F c) :=
  (direct_iff hs hu).trans (classify hs hq hp hu)

theorem direct_outside (hs : 0<1+2*s) (hq : QData s F L) (hp : LX.Peak F L c)
    (hu : 0<u) (hout : u∉interval F L c) :
    ∃ r, r < (1+2*s)/2 * FG.objective F L c ∧
      ∀ᶠ γ in 𝓝[>] (0:ℝ), direct s u γ < r := by
  obtain ⟨r,hr,hr'⟩ := outside hs hq hp hu hout
  refine ⟨r,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin,(gap_tends hs hu).eventually hr'] with γ hg h
  rwa [direct_eq hs hu hg]

end Planar.OK
