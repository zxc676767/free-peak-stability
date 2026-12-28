import ICYBase
import ICYProfile
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- The optimal profile, evaluated with the actual radial gauge. -/
def trial (K : Set (Space n)) (p : Space n) (s c : ℝ) (R : Dir n → ℝ) (ω : Dir n) :=
  IDE.alpha n s c (supportMask K p) R ω +
    IBF.xi K p ω * slope n s c (supportMask K p) R ω

def Approximable (K : Set (Space n)) (p : Space n) (G : Dir n → ℝ) :=
  ∀ ε>0, ∃ D E : Dual n → ℝ, Continuous D ∧ Continuous E ∧ (∀ l, l p = 1 → 0 ≤ D l) ∧
    (∀ l, E l ≤ 0) ∧ Integrable (fun ω => D (nu K 0 ω)) (σ n) ∧
    Integrable (fun ω => E (nu K 0 ω)) (σ n) ∧
    (∫ ω, |G ω - (D (nu K 0 ω) + IBF.xi K p ω * E (nu K 0 ω))| ∂σ n) < ε

theorem trial_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : Integrable R (σ n)) (hf : ICX.Factored K R) :
    Integrable (trial K p s c R) (σ n) ∧ Approximable K p (trial K p s c R) := by
  have hm := (mask_compact hz hk p).measurableSet
  have ha := alpha_int hi hm s c
  have hb := slope_int hi hm s c
  refine ⟨ICX.combine_int hk hz hp ha hb,fun ε he =>
    ICX.approx_pair hk hz hp ha (alpha_factored hk hz hf p s c)
      hb (slope_factored hk hz hf p s c) ?_ ?_ he⟩
  · filter_upwards [ae_restrict_mem hm] with ω hω
    exact (profile_sign hn hs hc _ _ ω).1 hω
  · exact Eventually.of_forall fun ω => (profile_sign hn hs hc _ _ ω).2

theorem raw_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hz : 0∈interior K) (hp : p∈K)
    (hi : Integrable F (σ n)) (hf : ICX.Factored K F) (b : ℝ) (x : Space n) :
    Integrable (trial K p s c (raw K F b x)) (σ n) ∧
    Approximable K p (trial K p s c (raw K F b x)) :=
  trial_approx hn hs hc hk hz hp (raw_int (by omega) hk hz hi b x) (raw_factored hf b x)

variable {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}

theorem aligned_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (h : OP.Aligned K A B C δ F) (hf : ICX.Factored K F) (hp : p∈K)
    (b : ℝ) (x : Space n) :
    Integrable (trial K p s c (raw K F b x)) (σ n) ∧
    Approximable K p (trial K p s c (raw K F b x)) :=
  raw_approx hn hs hc h.body h.center hp (h.square.integrable (by norm_num)) hf b x

/-- Specialization to the centered trace and the factor supplied by OW.sequence. -/
theorem centered_approx (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (hz : z∈interior K) (hf : OP.Factored K z W)
    (h : OP.Aligned (NJ.center K z) A B C δ (OP.component K z W))
    (hp : p∈NJ.center K z) (b : ℝ) (x : Space n) :
    let L := NJ.center K z
    let G := trial L p s c (raw L (OP.component K z W) b x)
    Integrable G (σ n) ∧ Approximable L p G :=
  aligned_approx hn hs hc h (component_factored hk hz hf) hp b x

end Planar.ICY
