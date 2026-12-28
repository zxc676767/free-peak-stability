import IBHIntegral
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IBH
open Dimension NP YH IDB
variable {n : ℕ} {K : Set (Space n)} {p : Space n} {s : ℝ}
  {r b v : Dual n → ℝ}

open NJ IBF
variable {μ : Measure (Dir n)}

/-- Angular integrand before the conditional radial integral. -/
def angular (K : Set (Space n)) (p : Space n) (s : ℝ) (r b v : Dual n → ℝ) (ω : Dir n) :=
  test n s r b v (nu K 0 ω,IBF.xi K p ω)

def normalCost (K : Set (Space n)) (s : ℝ) (r b v : Dual n → ℝ) (ω : Dir n) :=
  cost n s 0 (r (nu K 0 ω)) (b (nu K 0 ω)) (v (nu K 0 ω))

theorem angular_law [IsFiniteMeasure μ]
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hac : μ ≪ σ n)
    (h : μ.map (fun ω => (nu K 0 ω,IBF.xi K p ω)) = (μ.map (nu K 0)).prod (IBF.radial n))
    (hr : Integrable r (μ.map (nu K 0))) (hb : Integrable b (μ.map (nu K 0)))
    (hv : Integrable v (μ.map (nu K 0))) :
    Integrable (angular K p s r b v) μ ∧ Integrable (normalCost K s r b v) μ ∧
      (∫ ω, angular K p s r b v ω ∂μ) = ∫ ω, normalCost K s r b v ω ∂μ := by
  have hm := (OP.meas_nu hk hi).mono' hac
  have hj := hm.prodMk (xi_measurable hk hi hp).aemeasurable
  have ht := test_int hn hs hr hb hv
  have hc := cost_int hn hs hr hb hv
  rw [← h] at ht
  refine ⟨ht.comp_aemeasurable hj,hc.comp_aemeasurable hm,?_⟩
  exact (integral_map hj ht.1).symm.trans (by
    rw [h]
    exact (model_cost hn hs hr hb hv).trans (integral_map hm hc.1))

theorem zero_law
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hr : Integrable r ((zeroMass K p).map (nu K 0))) (hb : Integrable b ((zeroMass K p).map (nu K 0)))
    (hv : Integrable v ((zeroMass K p).map (nu K 0))) :
    Integrable (angular K p s r b v) (zeroMass K p) ∧
    Integrable (normalCost K s r b v) (zeroMass K p) ∧
    (∫ ω, angular K p s r b v ω ∂zeroMass K p) =
      ∫ ω, normalCost K s r b v ω ∂zeroMass K p := by
  haveI := zero_finite (by omega : 0<n) hk hi p
  exact angular_law hn hs hk hi hp (zero_ac K p) (joint hn hk hi hp) hr hb hv

theorem zero_cost
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hr : Integrable r ((zeroMass K p).map (nu K 0))) (hb : Integrable b ((zeroMass K p).map (nu K 0)))
    (hv : Integrable v ((zeroMass K p).map (nu K 0))) :
    (∫ ω, fee n s (r (nu K 0 ω)) (b (nu K 0 ω) + IDB.slope n (IBF.xi K p ω) *
      v (nu K 0 ω) - q n s * r (nu K 0 ω)) ∂zeroMass K p) =
    ∫ ω, cost n s 0 (r (nu K 0 ω)) (b (nu K 0 ω)) (v (nu K 0 ω)) ∂zeroMass K p :=
  (zero_law hn hs hk hi hp hr hb hv).2.2

end Planar.IBH
