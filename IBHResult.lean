import IBHMean
import IDEDual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical
namespace Planar.IBH
open Dimension NP YH IDB
variable {n : ℕ} {K : Set (Space n)} {p : Space n} {s : ℝ}
  {r b v : Dual n → ℝ}

open NJ IBF IDE

def normals (K : Set (Space n)) := (IBF.weight K).map (nu K 0)
def contact (p : Space n) : Set (Dual n) := {m | m p=1}

theorem contact_measurable (p : Space n) : MeasurableSet (contact p) :=
  (isClosed_eq (show Continuous (fun m : Dual n => m p) by fun_prop)
    continuous_const).measurableSet

/-- Integrated geometric fee expressed directly on the sphere. -/
def objective (K : Set (Space n)) (p : Space n) (s : ℝ) (r b v : Dual n → ℝ) :=
  ∫ ω, OP.power K ω * fee n s (r (nu K 0 ω))
    (b (nu K 0 ω) + IDB.slope n (IBF.xi K p ω) * v (nu K 0 ω) -
      q n s * r (nu K 0 ω)) ∂σ n

theorem objective_eq_loss (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hr : Integrable r (normals K))
    (hb : Integrable b (normals K)) (hv : Integrable v (normals K))
    (ho : ∀ᵐ m ∂normals K, m p ≠ 1 → v m=0) :
    objective K p s r b v = loss n s (normals K) r b v := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  have he := (whole_law hn hs hk hi hp hr hb hv ho).2.2
  rw [weight_integral (by omega : 0<n) hk hi] at he
  exact he.trans (integral_map hm (cost_int hn hs hr hb hv).1).symm

theorem off_trial (ht : Trial n s (normals K) (contact p) r b v) :
    ∀ᵐ m ∂normals K, m p ≠ 1 → v m=0 := by
  filter_upwards [ht.2.2.1] with m h
  intro hne
  simpa [Allowed,contact,hne] using h

theorem objective_trial (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hr : Integrable r (normals K))
    (ht : Trial n s (normals K) (contact p) r b v) :
    objective K p s r b v = loss n s (normals K) r b v :=
  objective_eq_loss hn hs hk hi hp hr ht.1 ht.2.1 (off_trial ht)

/-- Sharp evaluation for a fixed body, marked point and normal residual.
The equality criterion is modulo the actual pushforward of the angular measure. -/
theorem optimum (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (hr : Integrable r (normals K)) :
    ∃ c ∈ Ioo (-1:ℝ) 1,
      let B := alpha n s c (contact p) r
      let V := gamma n s c (contact p) r
      let M := value n s (normals K) (contact p) r
      Trial n s (normals K) (contact p) r B V ∧
      objective K p s r B V = M ∧
      ∀ b v, Trial n s (normals K) (contact p) r b v →
        M ≤ objective K p s r b v ∧ (objective K p s r b v = M ↔
          ∀ᵐ m ∂normals K, b m=B m ∧ v m=V m) := by
  have hm := contact_measurable p
  obtain ⟨c,hc,hbal⟩ := balance_exists hn hs (YJ.plus_nn (normals K) r)
    (YJ.minus_nn ((normals K).restrict (contact p)ᶜ) r)
    (YJ.minus_nn ((normals K).restrict (contact p)) r)
  have ht := calibrated hn hs hc hr hm hbal
  refine ⟨c,hc,ht,?_,?_⟩
  · rw [objective_trial hn hs hk hi hp hr ht]
    exact (IDE.exact hn hs hc hr hm hbal ht).2.mpr (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
  intro b v h
  rw [objective_trial hn hs hk hi hp hr h]
  exact IDE.exact hn hs hc hr hm hbal h


/-- The actual spatial normalization constraint in the spherical coordinates. -/
def normalization (K : Set (Space n)) (p : Space n) (s : ℝ) (r b v : Dual n → ℝ) :=
  ∫ ω, OP.power K ω * (b (nu K 0 ω)+IDB.slope n (IBF.xi K p ω)*v (nu K 0 ω)-
    q n s*r (nu K 0 ω)) ∂σ n

theorem mean_identity (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hr : Integrable r (normals K)) (hb : Integrable b (normals K)) (hv : Integrable v (normals K))
    (ho : ∀ᵐ m ∂normals K, m p ≠ 1 → v m=0) :
    normalization K p s r b v = ∫ m, b m+v m-q n s*r m ∂normals K := by
  have hm := (OP.meas_nu hk hi).mono' (weight_ac K)
  obtain ⟨ht,he⟩ := whole_mean hn hk hi hp hv ho
  have hb' : Integrable (fun ω => b (nu K 0 ω)) (IBF.weight K) := hb.comp_aemeasurable hm
  have hv' : Integrable (fun ω => v (nu K 0 ω)) (IBF.weight K) := hv.comp_aemeasurable hm
  have hr' : Integrable (fun ω => q n s * r (nu K 0 ω)) (IBF.weight K) :=
    (hr.comp_aemeasurable hm).const_mul _
  have hl := (hb.add hv).sub (hr.const_mul (q n s))
  change (∫ ω, OP.power K ω * (b (nu K 0 ω)+tilted K p v ω-
    q n s*r (nu K 0 ω)) ∂σ n) = _
  erw [← weight_integral (by omega : 0<n) hk hi,
    integral_sub (hb'.add ht) hr', integral_add hb' ht,he]
  refine Eq.trans ?_ (integral_map hm hl.1).symm
  simp only [Pi.sub_apply,Pi.add_apply]
  erw [integral_sub (hb'.add hv') hr',integral_add hb' hv']

theorem trial_iff (hn : 1<n) (hk : PR.Solid K) (hi : 0∈interior K) (hp : p∈K)
    (hr : Integrable r (normals K)) :
    Trial n s (normals K) (contact p) r b v ↔
      Integrable b (normals K) ∧ Integrable v (normals K) ∧
        (∀ᵐ m ∂normals K, Allowed (contact p) m (b m) (v m)) ∧
        normalization K p s r b v=0 := by
  constructor
  · intro ht
    exact ⟨ht.1,ht.2.1,ht.2.2.1,(mean_identity hn hk hi hp hr ht.1 ht.2.1
      (off_trial ht)).trans ht.2.2.2⟩
  rintro ⟨hb,hv,ha,he⟩
  have ho : ∀ᵐ m ∂normals K, m p ≠ 1 → v m=0 := by
    filter_upwards [ha] with m h
    intro hne
    simpa [Allowed,contact,hne] using h
  exact ⟨hb,hv,ha,(mean_identity hn hk hi hp hr hb hv ho).symm.trans he⟩

end Planar.IBH
