import OKCalibrate
import OKPeak

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.OK
open Dimension ND Ref BP BL PR LB
variable {s u γ m C a b k d r t y c : ℝ} {x : E}

variable {F L : ℝ → ℝ}

def aspect (F L : ℝ → ℝ) (c : ℝ) := FG.objective F L c / F (-c)

def ratio (s u ε : ℝ) :=
  FP.dist s (lawFn s u (chooseγ s u ε)) / Real.sqrt ε

theorem fit (hs : 0<1+2*s) (hq : QData s F L) (hc : Admissible s F L c) :
    let u := aspect F L c
    0<u ∧ 0<F (-c) ∧ u*F (-c)=FG.objective F L c ∧ Prices s c u (F (-c)) ∧
    ∃ a b d, a∈Icc (0:ℝ) 1 ∧ b≤d ∧ Balance s u a b d ∧ price s u a b d = FG.objective F L c := by
  intro u
  obtain ⟨hu,hh,he,hp⟩ := prices_formula hs hq hc.1
  refine ⟨hu,hh,he,hp,?_⟩
  obtain ⟨⟨A,hf⟩,_⟩ := hq
  have hc' : -c∈Ioo (-1:ℝ) 1 := ⟨neg_lt_neg hc.1.2,by linarith only [hc.1.1]⟩
  obtain ⟨p,hp',ep⟩ := ordinary hs hf hc.1 hc.2.2.1
  obtain ⟨m,hm,em⟩ := ordinary hs hf hc' hc.2.2.2
  rw [hc.2.1]
  exact combine hs hu (he.trans hc.2.1) hp' hm ep em

/-- Matching first-order distance for the actual anchored trapezoid laws.
The trial peak is allowed to shift. We optimize against all probability
gauges, without reducing the distance to mixed-area tests. -/
theorem calibrated (hs : 0<1+2*s) (hq : QData s F L) (hc : Admissible s F L c) :
    Tendsto (ratio s (aspect F L c)) (𝓝[>] 0)
      (𝓝 ((1+2*s)/2 * FG.objective F L c)) := by
  obtain ⟨hu,hh,he,hp,a,b,d,ha,hb,h₃,hm⟩ := fit hs hq hc
  rw [← he]
  exact exact_limit hs hu hh hc.1 hp ha hb h₃ (hm.trans he.symm)

theorem calibrated_iff (hs : 0<1+2*s) (hq : QData s F L)
    (hp : LX.Peak F L a) (hu : ∀ b, LX.Peak F L b → b=a) (hc : Admissible s F L c) :
    Tendsto (ratio s (aspect F L c)) (𝓝[>] 0)
      (𝓝 ((1+2*s)/2 * FG.objective F L a)) ↔ c=a := by
  constructor
  · intro h
    have he := mul_left_cancel₀ (show (1+2*s)/2≠0 by positivity)
      (tendsto_nhds_unique (calibrated hs hq hc) h)
    exact hu c ⟨hc.1,hp.2.1.trans_eq he.symm, fun _ hx => (hp.2.2 hx).trans_eq he.symm⟩
  rintro rfl
  exact calibrated hs hq hc

theorem optimal (hs : 0<1+2*s) (hh : Left s)
    (hq : QData s F L) (hp : LX.Peak F L c) :
    let u := aspect F L c
    (∀ᶠ ε in 𝓝[>] (0:ℝ), Law s (lawFn s u (chooseγ s u ε)) ∧
      V.errorV s (lawFn s u (chooseγ s u ε)) = ε) ∧
    Tendsto (ratio s u) (𝓝[>] 0) (𝓝 ((1+2*s)/2 * FG.objective F L c)) := by
  intro u
  have hc := at_peak hs hh hq hp
  have hu : 0<u := (fit hs hq hc).1
  refine ⟨?_,calibrated hs hq hc⟩
  filter_upwards [under_budget hs hu] with ε he
  exact ⟨(normalized hs hu he.2.1.le).1,he.2.2.2⟩

end Planar.OK
