import QEBudget
import YJResult
import ZTMotion

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YG
open Dimension ND NP NJ OQ OR
variable {m : ℕ} {K : Set (Space (m+2))}
  {S T H : ℕ → Set (Space (m+2))} {s b L E : ℝ}
  {F : Dir (m+2) → ℝ} {δ d l : ℕ → ℝ}
  {G : ℕ → Space (m+2) → ℝ} {R : ℕ → Trial m}

/-- Testing arbitrarily small budgets on a fixed family while retaining
the quadratic coefficient to an error smaller than the prescribed step. -/
theorem select_bad {n : ℕ} {A : ℝ → Space n → ℝ} {a q : ℝ}
    (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (ha : 0<a) (hL : 0<L)
    (hf : ∀ t>0, Law s (A t))
    (ht : Tendsto (fun t => V.errorV s (A t)/t^2) (𝓝[>] 0) (𝓝 q))
    (hq : q/a^2<L)
    (hb : ∃ᶠ ε in 𝓝[>] (0:ℝ), FP.modulus n s ε /Real.sqrt ε < b/Real.sqrt L) :
    ∃ t∈Ioo 0 a, FP.dist s (A t)/(t*a)<b ∧
      dist (V.errorV s (A t)/(t*a)^2) (q/a^2)<a := by
  let f := fun ε : ℝ => Real.sqrt ε / (Real.sqrt L * a)
  have hr := Real.sqrt_pos.mpr hL
  have hp := mul_pos hr ha
  have hv : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [f] using hi.sqrt.div_const (Real.sqrt L*a)
  have hu : Tendsto f (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,eventually_mem_nhdsWithin.mono fun ε hε =>
      div_pos (Real.sqrt_pos.mpr hε) hp⟩
  have hq' := (div_lt_iff₀ (sq_pos_of_pos ha)).mp hq
  have hclose := Metric.tendsto_nhds.mp ((ht.div_const (a^2)).comp hu) a ha
  obtain ⟨ε,hε,hz,he,hv',hw⟩ := (hb.and_eventually (eventually_mem_nhdsWithin.and
    ((hv.eventually_lt_const ha).and (((ht.comp hu).eventually_lt_const hq').and hclose)))).exists
  have hz' : 0<ε := hz
  have ht' := Real.sqrt_pos.mpr hz'
  have h₀ : 0<f ε := div_pos ht' hp
  have ht₀ : V.errorV s (A (f ε)) ≤ ε := by
    refine ((div_lt_iff₀ (sq_pos_of_pos h₀)).mp hv').le.trans_eq ?_
    unfold f
    rw [div_pow,mul_pow,Real.sq_sqrt hz'.le,Real.sq_sqrt hL.le]
    field_simp
  refine ⟨f ε,⟨h₀,he⟩,(div_lt_iff₀ (mul_pos h₀ ha)).mpr ?_,?_⟩
  · refine (HB.modulus_le hn hs (hf _ h₀) ht₀).trans_lt (((div_lt_iff₀ ht').mp hε).trans_eq ?_)
    unfold f
    field_simp
    ring
  rw [mul_pow,←div_div]
  exact hw

/-- The scale-normalized distance determines the true square-root
deficit coefficient for any positive limiting energy. -/
theorem normalized (hd : ∀ j, 0<d j) (hl : ∀ j, 0<l j) (hE : 0<E)
    (he : Tendsto (fun j => V.errorV s (G j)/(l j*d j)^2) atTop (𝓝 E))
    (hD : Tendsto (fun j => FP.dist s (G j)/(l j*d j)) atTop
      (𝓝 (YJ.joint s K F/(2*volume.real K)))) :
    Tendsto (fun j => FP.dist s (G j)/Real.sqrt (V.errorV s (G j))) atTop
      (𝓝 ((YJ.joint s K F/(2*volume.real K))/Real.sqrt E)) := by
  refine (hD.div he.sqrt (Real.sqrt_pos.mpr hE).ne').congr' ?_
  filter_upwards [he.eventually_const_lt hE] with j hj
  have hv : 0<V.errorV s (G j) :=
    lt_of_not_ge fun ha => not_le_of_gt hj (div_nonpos_of_nonpos_of_nonneg ha (sq_nonneg _))
  simp only [Pi.div_apply]
  rw [Real.sqrt_div hv.le,Real.sqrt_sq (mul_pos (hl j) (hd j)).le]
  have hp := mul_pos (hl j) (hd j)
  have hb := Real.sqrt_pos.mpr hv
  field_simp

end Planar.YG
