import Kernels
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace Planar

/-! Differentiation of the two kernels against arbitrary probability laws
on [0,1]. The support may carry mass at zero. -/

private def strip (q : ℝ) := Icc (q/2) (q+q/2) ×ˢ Icc (0:ℝ) 1

private lemma strip_pos {q : ℝ} (hq : 0 < q) {p : ℝ × ℝ} (hp : p ∈ strip q) :
    0 < p.1 := lt_of_lt_of_le (half_pos hq) hp.1.1

private lemma mem_strip {q v a : ℝ} (hv : v ∈ ball q (q/2)) (ha : a ∈ Icc (0:ℝ) 1) :
    (v,a) ∈ strip q := by
  rw [Real.ball_eq_Ioo] at hv
  exact ⟨⟨by linarith [hv.1], hv.2.le⟩, ha⟩

/-- The removable logarithmic singularities are controlled jointly in the
base and the exponent. We use two factors of a^(q/8), one per logarithm. -/
private lemma log_terms {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1) (strip q) ∧
    ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1 * Real.log p.2) (strip q) ∧
    ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1 * (Real.log p.2)^2) (strip q) := by
  let r := q/8
  have hr : 0 < r := by unfold r; positivity
  have hp : Continuous (fun p : ℝ × ℝ => p.2 ^ r) :=
    continuous_snd.rpow_const (fun _ => Or.inr hr.le)
  have hl : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ r * Real.log p.2) (strip q) := by
    refine ((Real.continuous_mul_log.comp hp).continuousOn.div_const r).congr ?_
    intro p h
    change p.2 ^ r * Real.log p.2 = p.2 ^ r * Real.log (p.2 ^ r) / r
    rcases lt_or_eq_of_le h.2.1 with ha | ha
    · rw [Real.log_rpow ha]
      field_simp
      ring
    · rw [← ha, Real.zero_rpow hr.ne']; simp
  have hb : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (p.1 - r - r)) (strip q) := by
    refine continuousOn_snd.rpow ((continuousOn_fst.sub continuousOn_const).sub
      continuousOn_const) (fun p h => Or.inr ?_)
    dsimp [r]
    linarith [show q/2 ≤ p.1 from h.1.1]
  have factor (p : ℝ × ℝ) (h : p ∈ strip q) :
      p.2 ^ p.1 = p.2 ^ (p.1-r-r) * p.2 ^ r * p.2 ^ r := by
    have hq' : q/2 ≤ p.1 := h.1.1
    rw [← Real.rpow_add' h.2.1 (by dsimp [r]; linarith : p.1-r-r+r ≠ 0),
        ← Real.rpow_add' h.2.1 (by dsimp [r]; linarith : p.1-r-r+r+r ≠ 0)]
    ring_nf
  refine ⟨continuousOn_snd.rpow continuousOn_fst (fun p h => Or.inr (strip_pos hq h)), ?_, ?_⟩
  · refine ((hb.mul hp.continuousOn).mul hl).congr ?_
    intro p h
    dsimp
    rw [factor p h]
    ring
  · refine ((hb.mul hl).mul hl).congr ?_
    intro p h
    dsimp
    rw [factor p h]
    ring

/-- Regularity needed for integration and for uniform domination on strips. -/
private structure RegularK (K : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ v, Measurable (K v)
  cont : ∀ {q : ℝ}, 0 < q → ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (strip q)

private lemma reg_F : RegularK F := by
  constructor
  · intro v
    unfold F
    fun_prop
  intro q hq
  obtain ⟨h0, _, _⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  refine ((h0.mul (hc.sub hv)).mul (hc.add (hv.mul (hc.sub ha)))).congr ?_
  intro p h
  dsimp [F]

private lemma reg_F1 : RegularK F1 := by
  constructor
  · intro v
    unfold F1
    fun_prop
  intro q hq
  obtain ⟨h0, h1, _⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  have ht : ContinuousOn (fun _ => (2:ℝ)) (strip q) := continuousOn_const
  refine (((((h1.neg.mul (hc.sub hv)).mul (hc.add (hv.mul (hc.sub ha)))).add (h0.mul ha)).add (((h0.mul ht).mul hv).mul (hc.sub ha))).neg).congr ?_
  intro p h
  dsimp [F1]
  ring

private lemma reg_F2 : RegularK F2 := by
  constructor
  · intro v
    unfold F2
    fun_prop
  intro q hq
  obtain ⟨h0, h1, h2⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  have ht : ContinuousOn (fun _ => (2:ℝ)) (strip q) := continuousOn_const
  refine ((((h2.mul (hc.sub hv)).mul (hc.add (hv.mul (hc.sub ha)))).add ((ht.mul h1.neg).mul (ha.add ((ht.mul hv).mul (hc.sub ha))))).sub ((h0.mul ht).mul (hc.sub ha))).congr ?_
  intro p h
  dsimp [F2]
  ring

private lemma reg_G : RegularK G := by
  constructor
  · intro v
    unfold G
    fun_prop
  intro q hq
  obtain ⟨h0, _, _⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  refine (((((h0.mul ha).mul hv).mul (hc.sub hv)).div_const 2)).congr ?_
  intro p h
  dsimp [G]
  rw [Real.rpow_add_one' h.2.1 (by linarith [strip_pos hq h] : p.1 + 1 ≠ 0)]

private lemma reg_G1 : RegularK G1 := by
  constructor
  · intro v
    unfold G1
    fun_prop
  intro q hq
  obtain ⟨h0, h1, _⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  have ht : ContinuousOn (fun _ => (2:ℝ)) (strip q) := continuousOn_const
  refine ((((((h1.neg.mul ha).mul hv).mul (hc.sub hv)).sub ((h0.mul ha).mul (hc.sub (ht.mul hv)))).div_const 2).neg).congr ?_
  intro p h
  dsimp [G1]
  rw [Real.rpow_add_one' h.2.1 (by linarith [strip_pos hq h] : p.1 + 1 ≠ 0)]
  ring

private lemma reg_G2 : RegularK G2 := by
  constructor
  · intro v
    unfold G2
    fun_prop
  intro q hq
  obtain ⟨h0, h1, h2⟩ := log_terms hq
  have hv : ContinuousOn (@Prod.fst ℝ ℝ) (strip q) := continuousOn_fst
  have ha : ContinuousOn (@Prod.snd ℝ ℝ) (strip q) := continuousOn_snd
  have hc : ContinuousOn (fun _ => (1:ℝ)) (strip q) := continuousOn_const
  have ht : ContinuousOn (fun _ => (2:ℝ)) (strip q) := continuousOn_const
  refine ((((h0.mul ha).add ((h1.neg.mul ha).mul (hc.sub (ht.mul hv)))).sub ((((h2.mul ha).mul hv).mul (hc.sub hv)).div_const 2)).neg).congr ?_
  intro p h
  dsimp [G2]
  rw [Real.rpow_add_one' h.2.1 (by linarith [strip_pos hq h] : p.1 + 1 ≠ 0)]
  ring

/-- The derivative with respect to the exponent holds at base zero too,
because the exponent is positive on a neighborhood. -/
private lemma d_rpow {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v : ℝ => a ^ v) (a^q * Real.log a) q := by
  rcases lt_or_eq_of_le ha with h | h
  · exact (Real.hasStrictDerivAt_const_rpow h q).hasDerivAt
  subst a
  rw [Real.zero_rpow hq.ne', zero_mul]
  apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
  exact (eventually_gt_nhds hq).mono (fun x hx => Real.zero_rpow hx.ne')

private lemma d_rpow_add_one {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v : ℝ => a ^ (v+1)) (a^(q+1) * Real.log a) q := by
  simpa [Function.comp_def] using
    (d_rpow ha (show 0 < q+1 by linarith)).comp q ((hasDerivAt_id' q).add_const 1)

theorem deriv_F {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v => F v a) (F1 q a) q := by
  have h := hasDerivAt_id' q
  unfold F F1
  convert ((d_rpow ha hq).mul (h.const_sub 1)).mul
    ((h.mul_const (1-a)).const_add 1) using 1
  ring

theorem deriv_F1 {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v => F1 v a) (F2 q a) q := by
  have h := hasDerivAt_id' q
  have h₁ := ((h.const_sub 1).const_mul (-Real.log a)).mul
    ((h.mul_const (1-a)).const_add 1)
  have h₂ := (h.const_mul 2).mul_const (1-a)
  unfold F1 F2
  convert ((d_rpow ha hq).mul ((h₁.add_const a).add h₂)).neg using 1
  ring

theorem deriv_G {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v => G v a) (G1 q a) q := by
  have h := hasDerivAt_id' q
  unfold G G1
  convert (((d_rpow_add_one ha hq).mul h).mul (h.const_sub 1)).div_const 2 using 1
  ring

theorem deriv_G1 {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    HasDerivAt (fun v => G1 v a) (G2 q a) q := by
  have h := hasDerivAt_id' q
  have h₁ := ((h.mul (h.const_sub 1)).mul_const (-Real.log a)).sub
    ((h.const_mul 2).const_sub 1)
  unfold G1 G2
  convert (((d_rpow_add_one ha hq).mul h₁).div_const 2).neg using 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → ℝ} {q : ℝ}

private lemma RegularK.uniform {K : ℝ → ℝ → ℝ} (h : RegularK K) (hq : 0 < q) :
    ∃ C : ℝ, ∀ a ∈ Icc (0:ℝ) 1, ∀ v ∈ ball q (q/2), ‖K v a‖ ≤ C := by
  have hc : IsCompact (strip q) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (h.cont hq)
  exact ⟨C, fun a ha v hv => hC (v,a) (mem_strip hv ha)⟩

private lemma RegularK.int {K : ℝ → ℝ → ℝ} (h : RegularK K) (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => K q (A w)) μ := by
  obtain ⟨C, hC⟩ := h.uniform hq
  refine (integrable_const C).mono' ((h.meas q).comp hm).aestronglyMeasurable ?_
  exact hs.mono fun w hw => hC (A w) hw q (mem_ball_self (half_pos hq))

private lemma RegularK.deriv_int {K L : ℝ → ℝ → ℝ} (h : RegularK K) (h' : RegularK L)
    (hd : ∀ {a v : ℝ}, 0 ≤ a → 0 < v → HasDerivAt (fun x => K x a) (L v a) v)
    (hm : Measurable A) (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (fun v => ∫ w, K v (A w) ∂μ) (∫ w, L q (A w) ∂μ) q := by
  obtain ⟨C, hC⟩ := h'.uniform hq
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v w => K v (A w)) (F' := fun v w => L v (A w)) (bound := fun _ => C)
    (half_pos hq)
    (Eventually.of_forall fun v => ((h.meas v).comp hm).aestronglyMeasurable)
    (h.int hm hs hq) ((h'.meas q).comp hm).aestronglyMeasurable
    (hs.mono fun w hw => hC (A w) hw) (integrable_const C) ?_).2
  exact hs.mono fun w hw v hv => hd hw.1 (strip_pos hq (mem_strip hv hw))

theorem integrable_F (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => F q (A w)) μ :=
  reg_F.int hm hs hq

theorem integrable_F1 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => F1 q (A w)) μ :=
  reg_F1.int hm hs hq

theorem integrable_F2 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => F2 q (A w)) μ :=
  reg_F2.int hm hs hq

theorem integrable_G (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => G q (A w)) μ :=
  reg_G.int hm hs hq

theorem integrable_G1 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => G1 q (A w)) μ :=
  reg_G1.int hm hs hq

theorem integrable_G2 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    Integrable (fun w => G2 q (A w)) μ :=
  reg_G2.int hm hs hq

theorem deriv_int_F (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (fun v => ∫ w, F v (A w) ∂μ) (∫ w, F1 q (A w) ∂μ) q :=
  reg_F.deriv_int reg_F1 (@deriv_F) hm hs hq

theorem deriv_int_F1 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (fun v => ∫ w, F1 v (A w) ∂μ) (∫ w, F2 q (A w) ∂μ) q :=
  reg_F1.deriv_int reg_F2 (@deriv_F1) hm hs hq

theorem deriv_int_G (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (fun v => ∫ w, G v (A w) ∂μ) (∫ w, G1 q (A w) ∂μ) q :=
  reg_G.deriv_int reg_G1 (@deriv_G) hm hs hq

theorem deriv_int_G1 (hm : Measurable A)
    (hs : ∀ᵐ w ∂μ, A w ∈ Icc (0:ℝ) 1) (hq : 0 < q) :
    HasDerivAt (fun v => ∫ w, G1 v (A w) ∂μ) (∫ w, G2 q (A w) ∂μ) q :=
  reg_G1.deriv_int reg_G2 (@deriv_G1) hm hs hq

end Planar
