import NCEndpoints
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.NS
open Dimension ND Ref JS NA NL NC
variable {n : ℕ} {s u v a b r t x y : ℝ} {A B C : Set (Space n)}
  {f g : Space n → ℝ}
variable {K : ℝ → Set (Space n)} {U : ℕ → ℝ → Set (Space n)}

def sect (s : ℝ) (K : ℝ → Set (Space n)) (y : ℝ) :=
  volume.real (K (T s y))

theorem parameters (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Flow K) :
    0 < BP.moment 1 (sect s K) 0 ∧
    M (density s K) = (BP.moment 1 (sect s K) 0)⁻¹ ∧
    V.errorV s (density s K) = FG.vgap n s (BP.moment 1 (sect s K)) := by
  obtain ⟨hf,hm,he⟩ := realize hn hs h
  have hv (y : ℝ) (hy : 0<y) :
      volume.real (level (density s K) y) = 1*sect s K y := by rw [he y hy.le,one_mul];rfl
  have ha : BP.moment 1 (sect s K) 0 = NL.mass s K := by
    simp [BP.moment,sect,NL.mass]
  exact ⟨ha.symm ▸ flow_mass hn hs h,hm.trans (congrArg Inv.inv ha.symm),
    (FG.volume_rules hn hs hf hv).2⟩

structure Shrink (U : ℕ → ℝ → Set (Space n)) (K : ℝ → Set (Space n)) : Prop where
  limit : Flow K
  flow : ∀ j, Flow (U j)
  mono : ∀ t, Antitone fun j => U j t
  cap : ∀ t, (⋂ j, U j t) = K t

theorem Shrink.incl (h : Shrink U K) (j : ℕ) (t : ℝ) : K t ⊆ U j t := by
  rw [← h.cap t]
  exact iInter_subset _ j

theorem Shrink.vol_limit (h : Shrink U K) (s y : ℝ) :
    Tendsto (fun j => sect s (U j) y) atTop (𝓝 (sect s K y)) := by
  have hu := tendsto_measure_iInter_atTop
    (μ:=(volume : Measure (Space n))) (fun i => ((h.flow i).compact (T s y)).measurableSet.nullMeasurableSet)
    (h.mono (T s y)) ⟨0,((h.flow 0).compact _).measure_lt_top.ne⟩
  rw [h.cap] at hu
  exact (ENNReal.tendsto_toReal (h.limit.compact _).measure_lt_top.ne).comp hu

theorem Shrink.moments (hn : 0<n) (hs : 0<1+(n:ℝ)*s) (h : Shrink U K)
    {k : ℕ} (hk : k≤2) :
    Tendsto (fun j => BP.moment 1 (sect s (U j)) k) atTop (𝓝 (BP.moment 1 (sect s K) k)) := by
  let W := fun j y => Real.exp (-y)*sect s (U j) y*y^k
  have hi (j : ℕ) : IntegrableOn (W j) (Ioi 0) := by
    have hv := BP.moment_int (flow_root hn (h.flow j) s) hs hk
    simpa only [root,CX.rroot measureReal_nonneg hn,W,sect] using hv
  simp only [BP.moment,pow_one]
  apply tendsto_integral_of_dominated_convergence (W 0)
    (fun j => (hi j).aestronglyMeasurable) (hi 0)
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp : 0<y := hy
    have hr : 0 ≤ sect s (U j) y := measureReal_nonneg
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (measureReal_mono
      (h.mono _ (Nat.zero_le j)) ((h.flow 0).compact _).measure_lt_top.ne) (Real.exp_pos _).le)
      (pow_nonneg hp.le k)
  exact Eventually.of_forall fun y => ((h.vol_limit s y).const_mul _).mul_const _
end Planar.NS
