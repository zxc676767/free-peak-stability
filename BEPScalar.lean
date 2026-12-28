import BEOResult
import BCEResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEP
open Dimension NP NJ OP OQ BEO
variable {n : ℕ} {s c b d R L : ℝ} {K A B : Set (Space n)}
    {x p : Space n} {ω : Dir n} {F G D : Dir n → ℝ} {C : Set (Dir n)}
    {S Y : ℕ → Set (Space n)} {U V : ℕ → Dir n → ℝ} {M : ℕ → Set (Dir n)}
    {Z : ℕ → ℝ × Space n}
variable {ε : ℕ → ℝ}

variable {u v w : ℝ}
theorem scalar (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
    let f := fun c => IDE.payoff n s (-c) u v w
    ContinuousOn f (Ioo (-1:ℝ) 1) ∧ ConcaveOn ℝ (Ioo (-1:ℝ) 1) f ∧
    Tendsto f (𝓝[>] (-1:ℝ)) (𝓝 0) ∧ Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have he : (fun c => IDE.payoff n s (-c) u v w) =
      (fun c => u*YH.price n s (-c)+v*BCL.negPrice n s c 1+w*BCL.negPrice n s c 0) := by
    simp only [IDE.payoff,neg_neg,BCL.negPrice,one_ne_zero,if_false,if_true]
  rw [he]
  have hp : ContinuousOn (fun c => YH.price n s (-c)) (Ioo (-1:ℝ) 1) :=
    (YH.price_cont (by omega) hs).comp continuous_neg.continuousOn fun _ hc => YJ.flip hc
  obtain ⟨h₀,h₁⟩ := BCE.price_limits (by omega) hs
  obtain ⟨h₂,h₃⟩ := BCE.negative_limits hn hs 1
  obtain ⟨h₄,h₅⟩ := BCE.negative_limits hn hs 0
  refine ⟨((continuousOn_const.mul hp).add
    (continuousOn_const.mul (BCT.negative_continuous hn hs 1))).add
    (continuousOn_const.mul (BCT.negative_continuous hn hs 0)),?_,?_,?_⟩
  · exact ((ConcaveOn.smul hu (BCT.positive_concave (by omega) hs)).add
      (ConcaveOn.smul hv (BCT.negative_concave hn hs 1))).add
      (ConcaveOn.smul hw (BCT.negative_concave hn hs 0))
  · simpa only [Function.comp_def,mul_zero,zero_add] using
      ((((h₁.comp tendsto_neg_nhdsGT_neg).const_mul u).add (h₂.const_mul v)).add (h₄.const_mul w))
  simpa only [Function.comp_def,mul_zero,zero_add] using
    ((((h₀.comp tendsto_neg_nhdsLT).const_mul u).add (h₃.const_mul v)).add (h₅.const_mul w))

theorem path (hn : 1<n) (hs : 0<1+(n:ℝ)*s) (hk : PR.Solid K) (hi : 0∈interior K)
    (hf : Integrable F (σ n)) (p : Space n) (z : ℝ × Space n) :
    let f := fun c => fit s c K F (ICW.contact K p) z.1 z.2
    ContinuousOn f (Ioo (-1:ℝ) 1) ∧ ConcaveOn ℝ (Ioo (-1:ℝ) 1) f ∧
    Tendsto f (𝓝[>] (-1:ℝ)) (𝓝 0) ∧ Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0) := by
  dsimp only
  simp_rw [contact_payoff hk hi hf]
  exact scalar hn hs (YJ.plus_nn _ _) (YJ.minus_nn _ _) (YJ.minus_nn _ _)

theorem maximum [Nontrivial (Space n)] (hn : 1<n) (hs : 0<1+(n:ℝ)*s)
    (hk : PR.Solid K) (hi : 0∈interior K) (hf : Integrable F (σ n)) (p : Space n) :
    ∃ c∈Ioo (-1:ℝ) 1, ∀ t∈Ioo (-1:ℝ) 1,
      BEO.value s t K F (ICW.contact K p) ≤ BEO.value s c K F (ICW.contact K p) := by
  obtain ⟨hl,hr⟩ := (path hn hs hk hi hf p 0).2.2
  refine BCE.open_max (by norm_num : (-1:ℝ)<1) hl hr ?_
    (fun _ hc => value_le hn hs hc _ _ _ _ _) ?_
  · intro c hc
    exact le_ciInf fun b => le_ciInf (fit_nonneg hn hs hc _ _ _ b)
  intro c hc r hr
  obtain ⟨z,hz⟩ := attained hn hs hc hk hi hf (ICW.contact_meas K p)
  have h := (path hn hs hk hi hf p z).1.upperSemicontinuousOn c hc r (hz.trans_lt hr)
  filter_upwards [self_mem_nhdsWithin,h] with t ht hl'
  exact (value_le hn hs ht K F (ICW.contact K p) z.1 z.2).trans_lt hl'

end Planar.BEP
