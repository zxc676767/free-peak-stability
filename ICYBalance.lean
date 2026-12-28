import ICYNormal
import IBHMean
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.ICY
open Dimension ND NP NJ OP OQ ICW
variable {n : ℕ} {K : Set (Space n)} {p z x : Space n}
  {F R : Dir n → ℝ} {s c b ε : ℝ} {W : NJ.Edge n}

/-- The unaveraged slope has the calibrated first moment even on a
positive-mass contact stratum. -/
theorem balanced_mean (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K)
    (hz : 0∈interior K) (hp : p∈K) (hi : Integrable R (σ n)) (hf : ICX.Factored K R)
    (hc : c∈Ioo (-1:ℝ) 1)
    (hb : IDE.Balance n s c (YJ.plus (IBF.weight K) R)
      (YJ.minus ((IBF.weight K).restrict (supportMask K p)ᶜ) R)
      (YJ.minus ((IBF.weight K).restrict (supportMask K p)) R)) :
    (∫ ω, trial K p s c R ω ∂IBF.weight K) = YH.q n s * (∫ ω, R ω ∂IBF.weight K) := by
  obtain ⟨f,_,hf',he⟩ := extract_dual hk hz hi hf
  obtain ⟨_,hg,ho⟩ := dual_data p s c hf'
  obtain ⟨ht,hu⟩ := IBH.whole_mean hn hk hz hp hg ho
  have hd := dual_field hk hz he p s c
  have hr := (ICX.weight_int_iff hk hz).mpr hi
  obtain ⟨ha,hv,_,hm⟩ := IDE.calibrated hn hs hc hr (mask_compact hz hk p).measurableSet hb
  have heq : trial K p s c R =ᵐ[IBF.weight K]
      (fun ω => IDE.alpha n s c (supportMask K p) R ω +
        IBH.tilted K p (IDE.gamma n s c (level p) f) ω) := by
    filter_upwards [hd] with ω hω
    rw [trial,slope,IBH.tilted,IDB.slope,hω.2]
    ring
  have hv' : (∫ ω, IDE.gamma n s c (level p) f (nu K 0 ω) ∂IBF.weight K) =
      ∫ ω, IDE.gamma n s c (supportMask K p) R ω ∂IBF.weight K :=
    integral_congr_ae (hd.mono fun _ hω => hω.2.symm)
  rw [integral_congr_ae heq,integral_add ha ht,hu,hv']
  erw [integral_sub (ha.add hv) (hr.const_mul (YH.q n s)),integral_add ha hv,
    integral_const_mul] at hm
  exact sub_eq_zero.mp hm

/-- The optimizing field simultaneously realizes the angular value and
the exact volume constraint with the same choice of balancing quantile. -/
theorem balanced_best {A B C : ℕ → Set (Space n)} {δ : ℕ → ℝ}
    (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (h : OP.Aligned K A B C δ F) (hf : ICX.Factored K F) (hp : p∈K) (b : ℝ) (x : Space n) :
    let R := raw K F b x
    ∃ c∈Ioo (-1:ℝ) 1, Integrable (actual K p s c R) (IBF.weight K) ∧
      (∫ ω, actual K p s c R ω ∂IBF.weight K) =
        IDE.value n s (σ n) (supportMask K p) (YJ.residual K F b x) ∧
      Integrable (trial K p s c R) (σ n) ∧ Approximable K p (trial K p s c R) ∧
      (∫ ω, OP.power K ω * trial K p s c R ω ∂σ n) =
        YH.q n s * (∫ ω, YJ.residual K F b x ω ∂σ n) := by
  let R := raw K F b x
  have hr := raw_int (by omega : 0<n) h.body h.center (h.square.integrable (by norm_num)) b x
  have hh := raw_factored hf b x
  obtain ⟨c,hc,hb⟩ := IDE.balance_exists hn hs (YJ.plus_nn (IBF.weight K) R)
    (YJ.minus_nn ((IBF.weight K).restrict (supportMask K p)ᶜ) R)
    (YJ.minus_nn ((IBF.weight K).restrict (supportMask K p)) R)
  obtain ⟨ht,he⟩ := actual_best hn hs h.body h.center hp hr hh hc hb
  obtain ⟨hi,ha⟩ := trial_approx hn hs hc h.body h.center hp hr hh
  refine ⟨c,hc,ht,he.trans (value_raw h.body h.center F b x p s),hi,ha,?_⟩
  have hu := balanced_mean hn hs h.body h.center hp hr hh hc hb
  rw [ICX.weight_integral h.body h.center,ICX.weight_integral h.body h.center] at hu
  exact hu

end Planar.ICY
