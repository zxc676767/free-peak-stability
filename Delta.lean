import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Section 8, Theorem 8.6.  Real-variable comparison and explicit candidate.
The hypotheses about the moments are stated separately from the consequences
proved here. In particular the proof from (8.10) does not assume strictness
of the final determinant comparison.
-/
noncomputable section
namespace Planar.Delta

open Filter Topology

def c (q : ℝ) := q * (1 - q ^ 2)
def c₁ (q : ℝ) := 1 - 3 * q ^ 2
def K (q P P₁ P₂ : ℝ) := 2 * c₁ q * P₁ + 6 * q * P - c q * P₂
def detAt (f : ℝ → ℝ) (q : ℝ) :=
  (deriv f q) ^ 2 - f q * deriv (deriv f) q

/-- A polynomial certificate for the sign of K. Handles q = 1 without division. -/
theorem K_certificate (q P P₁ P₂ : ℝ) :
    (2*q+1)*P*K q P P₁ P₂ =
    ((2*q+1)*P - q*(q+1)*P₁) * (6*q*P + (2*q+1)*(1-q)*P₁)
    + (1-q)*(2*q^2+2*q+1)*P*P₁
    + (2*q+1)*c q*(P₁^2 - P*P₂) := by
  unfold K c c₁
  ring

theorem c_nonneg {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) : 0 ≤ c q := by
  have h : 0 ≤ 1 - q := sub_nonneg.mpr hu
  rw [show c q = q * (1 + q) * (1 - q) by unfold c; ring]
  positivity

/-- The prior log-concavity bound and moment slope estimates suffice. -/
theorem K_nonneg {q P P₁ P₂ : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hp : 0 < P) (hd : 0 ≤ P₁) (hs : q*(q+1)*P₁ ≤ (2*q+1)*P)
    (hD : 0 ≤ P₁^2 - P*P₂) : 0 ≤ K q P P₁ P₂ := by
  have h : 0 ≤ 1 - q := sub_nonneg.mpr hu
  have ht : 0 ≤ (2*q+1)*P - q*(q+1)*P₁ := sub_nonneg.mpr hs
  have hc := c_nonneg hq hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < (2*q+1)*P by positivity)
  rw [K_certificate]
  positivity

/-- The expansion uses q*η₂ - 2*η₁ to remove a denominator. -/
theorem difference {q P P₁ P₂ Q Q₁ Q₂ η₀ η₁ η₂ : ℝ}
    (h₀ : P - Q = c q * η₀)
    (h₁ : P₁ - Q₁ = c₁ q * η₀ - c q * η₁)
    (h₂ : P₂ - Q₂ = -6*q*η₀ - 2*c₁ q*η₁ + c q*η₂) :
    (P₁^2 - P*P₂) - (Q₁^2 - Q*Q₂) =
      (K q P P₁ P₂ + K q Q Q₁ Q₂)/2 * η₀
      + ((P + Q) * (2*q^2) + (P₁ + Q₁) * c q) * (-η₁)
      + (P + Q)/2 * (1 - q^2) * (2*η₁ - q*η₂) := by
  calc
    _ = (P₁ + Q₁) * (P₁ - Q₁) - (P + Q)/2 * (P₂ - Q₂)
          - (P₂ + Q₂)/2 * (P - Q) := by ring
    _ = _ := by
      rw [h₀, h₁, h₂]
      unfold K c c₁
      ring

/-- Given the three signs (8.10), the middle term alone forces strictness. -/
theorem strict_of_signs {q P P₁ P₂ Q Q₁ Q₂ η₀ η₁ η₂ : ℝ}
    (hq : 0 < q) (hu : q ≤ 1)
    (hp : 0 < P) (hd : 0 ≤ P₁) (hs : q*(q+1)*P₁ ≤ (2*q+1)*P)
    (hD : 0 ≤ P₁^2 - P*P₂)
    (hp' : 0 < Q) (hd' : 0 ≤ Q₁) (hs' : q*(q+1)*Q₁ ≤ (2*q+1)*Q)
    (hD' : 0 ≤ Q₁^2 - Q*Q₂)
    (h₀ : P - Q = c q * η₀)
    (h₁ : P₁ - Q₁ = c₁ q * η₀ - c q * η₁)
    (h₂ : P₂ - Q₂ = -6*q*η₀ - 2*c₁ q*η₁ + c q*η₂)
    (he₀ : 0 ≤ η₀) (he₁ : η₁ < 0) (he₂ : η₂ - 2*η₁/q ≤ 0) :
    Q₁^2 - Q*Q₂ < P₁^2 - P*P₂ := by
  apply sub_pos.mp
  rw [difference h₀ h₁ h₂]
  have hK := K_nonneg hq hu hp hd hs hD
  have hK' := K_nonneg hq hu hp' hd' hs' hD'
  have hc := c_nonneg hq hu
  have hneg : 0 < -η₁ := neg_pos.mpr he₁
  have htail : 0 ≤ 2*η₁ - q*η₂ := by
    rw [mul_comm q, sub_nonneg]
    exact (le_div_iff₀ hq).mp (sub_nonpos.mp he₂)
  have hsqr : 0 ≤ 1 - q^2 := by nlinarith
  positivity

theorem W_strict {q plusW W η₀ : ℝ} (hq : 0 < q) (hη : 0 < η₀)
    (h : plusW - W = 2*(q+1)*η₀) : W < plusW := by
  apply sub_pos.mp
  rw [h]
  positivity

theorem dc (x : ℝ) : HasDerivAt c (c₁ x) x := by
  have h := hasDerivAt_id' x
  convert h.mul ((h.pow 2).const_sub 1) using 1
  unfold c₁
  ring

theorem dc₁ (x : ℝ) : HasDerivAt c₁ (-6*x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul (3:ℝ)).const_sub 1 using 1
  ring

/-- Two differentiations of the Mellin difference. No interchange of
differentiation and integration is assumed here beyond the inputs for I. -/
theorem difference_jet {q : ℝ} {P Q I : ℝ → ℝ} (hq : 0 < q)
    (hbase : ∀ v : ℝ, 0 < v → P v - Q v = c v * I v)
    (hQ : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ Q v)
    (hI : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ I v)
    (hQ₂ : DifferentiableAt ℝ (deriv Q) q)
    (hI₂ : DifferentiableAt ℝ (deriv I) q) :
    deriv P q - deriv Q q = c₁ q * I q + c q * deriv I q ∧
    deriv (deriv P) q - deriv (deriv Q) q =
      -6*q*I q + 2*c₁ q*deriv I q + c q*deriv (deriv I) q := by
  have first (x : ℝ) (hx : 0 < x) :
      deriv P x = deriv Q x + (c₁ x * I x + c x * deriv I x) := by
    have he : P =ᶠ[𝓝 x] (fun v => Q v + c v * I v) := by
      filter_upwards [lt_mem_nhds hx] with v hv
      linarith [hbase v hv]
    exact (((hQ x hx).hasDerivAt.add ((dc x).mul (hI x hx).hasDerivAt)).congr_of_eventuallyEq he).deriv
  refine ⟨by rw [first q hq]; ring, ?_⟩
  have he : deriv P =ᶠ[𝓝 q] (fun v => deriv Q v + (c₁ v * I v + c v * deriv I v)) := by
    filter_upwards [lt_mem_nhds hq] with v hv
    exact first v hv
  have hd := (hQ₂.hasDerivAt.add (((dc₁ q).mul (hI q hq).hasDerivAt).add
    ((dc q).mul hI₂.hasDerivAt))).congr_of_eventuallyEq he
  rw [hd.deriv]
  ring

/-- The prior estimates for one normalized moment curve. -/
structure Bounds (f : ℝ → ℝ) (q : ℝ) : Prop where
  pos : 0 < f q
  mono : 0 ≤ deriv f q
  upper : q*(q+1)*deriv f q ≤ (2*q+1)*f q
  logConcavity : 0 ≤ detAt f q

/-- Comparison of the actual derivatives, conditional on the Mellin identity,
the prior bounds and the three signs. Here η₀ = I(q), η₁ = -I'(q), η₂ = I''(q). -/
theorem comparison {q : ℝ} {P Q I : ℝ → ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hbase : ∀ v : ℝ, 0 < v → P v - Q v = c v * I v)
    (hQ : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ Q v)
    (hI : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ I v)
    (hQ₂ : DifferentiableAt ℝ (deriv Q) q)
    (hI₂ : DifferentiableAt ℝ (deriv I) q)
    (bp : Bounds P q) (bq : Bounds Q q)
    (h₀ : 0 ≤ I q) (h₁ : 0 < deriv I q)
    (h₂ : deriv (deriv I) q + 2 * deriv I q / q ≤ 0) :
    detAt Q q < detAt P q := by
  obtain ⟨h1,h2⟩ := difference_jet hq hbase hQ hI hQ₂ hI₂
  exact strict_of_signs (η₁ := -deriv I q) (η₂ := deriv (deriv I) q)
    hq hu bp.pos bp.mono bp.upper bp.logConcavity
    bq.pos bq.mono bq.upper bq.logConcavity (hbase q hq)
    (by rw [h1]; ring) (by rw [h2]; ring)
    h₀ (neg_neg_of_pos h₁) (by simpa only [mul_neg, neg_div, sub_neg_eq_add] using h₂)

/-- Closed comparison moment at a fixed slope p and knot b. -/
def shape (p b v : ℝ) : ℝ :=
  let k := (1-p)/(1-b)
  let L := p+k
  L^2 - k*(L+p*b+(1-p*b)*v)*b^v

theorem shape_closed {p b v : ℝ} (hb : 0 < b) (ht : b < 1) :
    p*(v+1)*b^v - p^2*v*b^(v+1) +
      (p+(1-p)/(1-b))^2*(1-(v+1)*b^v+v*b^(v+1)) = shape p b v := by
  have h : 1 - b ≠ 0 := (sub_pos.mpr ht).ne'
  rw [Real.rpow_add hb, Real.rpow_one]
  unfold shape
  dsimp
  field_simp
  ring

theorem shape_jet {b : ℝ} (p v : ℝ) (hb : 0 < b) :
    let k := (1-p)/(1-b)
    let L := p+k
    let R := 1-p*b
    let U := L+p*b+R*v
    HasDerivAt (shape p b) (-k*b^v*(R+U*Real.log b)) v ∧
    HasDerivAt (deriv (shape p b))
      (-k*b^v*(2*R*Real.log b+U*(Real.log b)^2)) v := by
  let k := (1-p)/(1-b)
  let L := p+k
  let R := 1-p*b
  let U : ℝ → ℝ := fun x => L+p*b+R*x
  have hU (x : ℝ) : HasDerivAt U R x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul R).const_add (L+p*b))
  have hex (x : ℝ) : HasDerivAt (fun t : ℝ => b^t) (b^x*Real.log b) x := by
    simpa using ((hasDerivAt_const x b).rpow (hasDerivAt_id' x) hb)
  let d : ℝ → ℝ := fun x => -k*b^x*(R+U x*Real.log b)
  have hd (x : ℝ) : HasDerivAt (shape p b) (d x) x := by
    convert ((((hU x).const_mul k).mul (hex x)).const_sub (L^2)) using 1
    unfold d
    ring
  have hd' : deriv (shape p b) = d := funext fun x => (hd x).deriv
  refine ⟨hd v, ?_⟩
  rw [hd']
  convert (((hex v).const_mul (-k)).mul (((hU v).mul_const (Real.log b)).const_add R)) using 1
  ring

/-- Explicit specialization to the candidate of (8.9), including q = 1. -/
theorem sharp_model_comparison {p b q : ℝ} {P I : ℝ → ℝ} (hb : 0 < b)
    (hq : 0 < q) (hu : q ≤ 1)
    (hbase : ∀ v : ℝ, 0 < v → P v - shape p b v = c v * I v)
    (hI : ∀ v : ℝ, 0 < v → DifferentiableAt ℝ I v)
    (hI₂ : DifferentiableAt ℝ (deriv I) q)
    (bp : Bounds P q) (bq : Bounds (shape p b) q)
    (h₀ : 0 ≤ I q) (h₁ : 0 < deriv I q)
    (h₂ : deriv (deriv I) q + 2 * deriv I q / q ≤ 0) :
    detAt (shape p b) q < detAt P q :=
  comparison hq hu hbase (fun v _ => (shape_jet p v hb).1.differentiableAt)
    hI (shape_jet p q hb).2.differentiableAt hI₂ bp bq h₀ h₁ h₂


/-- Logarithmic inequality for the two averaged kernels on (0,1). -/
theorem log_bound {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    t * (-Real.log t) < 1 - t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hi : t⁻¹ ≠ 1 := by simpa using ht1.ne
  have hx := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) hi
  rw [Real.log_inv] at hx
  convert mul_lt_mul_of_pos_left hx ht using 1
  rw [mul_sub, mul_inv_cancel₀ ht0, mul_one]

/-- Pointwise sign for t² times each second derivative in the kernel proof.
The calculus formula is an input, modelled here by the displayed expressions. -/
theorem log_kernels {q t X Y I J : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (ht : 0 < t) (ht1 : t < 1)
    (hX : 0 < X) (hY : Y ≤ 0) (hsec : -Y ≤ X/(1-t))
    (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    let x := -Real.log t
    0 < X + q*t*Y*x + q*(q+1)*I ∧
    0 < 2*X*(1+x) + t*Y*(q*x^2-2*x) + q*(q+1)*J := by
  let x := -Real.log t
  have hx : 0 < x := neg_pos.mpr (Real.log_neg ht ht1)
  have htx : q*(t*x) < 1 - t :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hu) (log_bound ht ht1)
  have hc : 0 < X + q*t*Y*x := by
    rcases hY.eq_or_lt with he | hy
    · rw [he]
      simpa using hX
    · have ha := (le_div_iff₀ (sub_pos.mpr ht1)).mp hsec
      have hb := mul_lt_mul_of_neg_left htx hy
      linarith only [ha, hb]
  have he : 0 ≤ -2*t*Y*x := by
    rw [show -2*t*Y*x = 2*t*(-Y)*x by ring]
    have hny : 0 ≤ -Y := neg_nonneg.mpr hY
    positivity
  constructor
  · exact add_pos_of_pos_of_nonneg hc (by positivity)
  · change 0 < 2*X*(1+x) + t*Y*(q*x^2-2*x) + q*(q+1)*J
    have hpos : 0 < X*(2+x) + x*(X+q*t*Y*x) + (-2*t*Y*x) + q*(q+1)*J := by
      positivity
    linarith only [hpos]

/-- Moment monotonicity implies the upper slope hypothesis for q(q+1)E(q)/2. -/
theorem normalized_slope (q M M₁ : ℝ) (hM : M₁ ≤ 0) :
    q*(q+1)*((2*q+1)*M/2 + q*(q+1)*M₁/2) ≤ (2*q+1)*(q*(q+1)*M/2) := by
  have ht := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q*(q+1))) hM
  linarith only [ht]


/-! Algebra of the one-constraint inequality and the explicit refinement. -/

def sharpR (q r : ℝ) : ℝ := q*r^3 + (q^2+(1-q)^2)*r^4/4
def B (q r : ℝ) : ℝ := r + (2*q-1)*r^2/2
def U (q r : ℝ) : ℝ := 1-(1-q)*r-q*(1-q)*r^2/2

/-- Exact splitting in the proof of (8.5). -/
theorem three_remainders (q r P P₁ P₂ : ℝ) :
    (P₁^2-P*P₂) - sharpR q r =
      (P₁ - B q r)*(P₁ + B q r) + P*(r^2 - P₂) + r^2*(U q r-P) := by
  unfold sharpR B U
  ring

theorem B_nonneg {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ B q r := by
  unfold B
  nlinarith [mul_nonneg hq.le (sq_nonneg r)]

/-- Eq. (8.5) from the three one-dimensional estimates. -/
theorem planar_bound {q r P P₁ P₂ : ℝ} (hq : 0 < q)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hP : 0 < P) (hu : P ≤ U q r)
    (h₁ : B q r ≤ P₁) (h₂ : P₂ ≤ r^2) :
    sharpR q r ≤ P₁^2-P*P₂ := by
  have hB := B_nonneg hq hr hr'
  have hd := hB.trans h₁
  have hA := sub_nonneg.mpr h₁
  have hC := sub_nonneg.mpr h₂
  have hU := sub_nonneg.mpr hu
  apply sub_nonneg.mp
  rw [three_remainders]
  positivity

/-- A general slack decomposition for (8.8), with a free candidate gain J. -/
theorem gain_split (q r P P₁ P₂ J : ℝ) :
    (P₁^2-P*P₂) - (sharpR q r + J*(2*B q r + J + (1-q)*r^2)) =
    (P₁-B q r-J)*(P₁+B q r+J) + P*(r^2-P₂) + r^2*(U q r-P-(1-q)*J) := by
  unfold sharpR B U
  ring

/-- Lower bound retaining the full second remainder, after using W ≥ C H².
The integral and derivative estimates are explicit hypotheses. -/
theorem explicit_gain {q r H C P P₁ P₂ W T : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 0 ≤ C)
    (hw : C*H^2 ≤ W) (hT : T ≤ r^2)
    (h₀ : U q r-P = q*(1-q)*W/2)
    (h₁ : q*W/2+(1-q)*(r^2-T)/2 ≤ P₁-B q r) :
    let J := q*C*H^2/2
    sharpR q r + J*(2*B q r + J + (1-q)*r^2) + P*(r^2-P₂) ≤ P₁^2-P*P₂ := by
  let J := q*C*H^2/2
  have hq' := sub_nonneg.mpr hu
  have ht := sub_nonneg.mpr hT
  have hJ : 0 ≤ J := by unfold J; positivity
  have hJ' : J ≤ q*W/2 := by
    unfold J
    linarith only [mul_le_mul_of_nonneg_left hw hq.le]
  have hx : 0 ≤ P₁-B q r-J := by
    linarith only [h₁, hJ', mul_nonneg hq' ht]
  have hy : 0 ≤ P₁+B q r+J := by
    linarith only [B_nonneg hq hr hr', hx, hJ]
  have hz : 0 ≤ U q r-P-(1-q)*J := by
    linarith only [h₀, mul_le_mul_of_nonneg_left hJ' hq']
  change sharpR q r + J*(2*B q r + J + (1-q)*r^2) + P*(r^2-P₂) ≤ _
  linarith only [gain_split q r P P₁ P₂ J, mul_nonneg hx hy, mul_nonneg (sq_nonneg r) hz]

/-- Strict improvement (8.8) for positive second remainder. -/
theorem explicit_gain_strict {q r H C P P₁ P₂ W T : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 0 ≤ C)
    (hw : C*H^2 ≤ W) (hT : T ≤ r^2)
    (h₀ : U q r-P = q*(1-q)*W/2)
    (h₁ : q*W/2+(1-q)*(r^2-T)/2 ≤ P₁-B q r)
    (hP : 0 < P) (h₂ : P₂ < r^2) :
    let J := q*C*H^2/2
    sharpR q r + J*(2*B q r + J + (1-q)*r^2) < P₁^2-P*P₂ := by
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hP (sub_pos.mpr h₂)))
    (explicit_gain hq hu hr hr' hC hw hT h₀ h₁)


/-! The exact example after Corollary 8.8.  The functions below are the
two closed moment formulas. Evaluation uses real derivatives and log bounds. -/

def exampleMinus (v : ℝ) : ℝ :=
  v*(v+1)/72 + (76 + 12*v)/81 - (8/9)*(19/18+v)*(1/16:ℝ)^v

def exampleMinusD (v : ℝ) : ℝ :=
  (2*v+1)/72 + 12/81 - (8/9)*(1/16:ℝ)^v*(1+(19/18+v)*Real.log (1/16))

theorem exampleMinus_jet (v : ℝ) :
    HasDerivAt exampleMinus (exampleMinusD v) v ∧
    HasDerivAt (deriv exampleMinus)
      (1/36 - (8/9)*(1/16:ℝ)^v*(2*Real.log (1/16)+(19/18+v)*(Real.log (1/16))^2)) v := by
  have hex (x : ℝ) : HasDerivAt (fun t : ℝ => (1/16:ℝ)^t)
      ((1/16:ℝ)^x*Real.log (1/16)) x := by
    simpa using ((hasDerivAt_const x (1/16:ℝ)).rpow (hasDerivAt_id' x) (by norm_num))
  have hd (x : ℝ) : HasDerivAt exampleMinus (exampleMinusD x) x := by
    have t := hasDerivAt_id' x
    have A := (t.mul (t.add_const 1)).div_const (72:ℝ)
    have B' := ((t.const_mul (12:ℝ)).const_add (76:ℝ)).div_const (81:ℝ)
    have C := ((t.const_add (19/18:ℝ)).const_mul (8/9:ℝ)).mul (hex x)
    convert (A.add B').sub C using 1
    unfold exampleMinusD
    ring
  have hd' : deriv exampleMinus = exampleMinusD := funext fun x => (hd x).deriv
  refine ⟨hd v, ?_⟩
  rw [hd']
  have hL := ((((hasDerivAt_id' v).const_mul (2:ℝ)).add_const 1).div_const 72).add_const (12/81:ℝ)
  have hR := ((hex v).const_mul (8/9:ℝ)).mul
    ((((hasDerivAt_id' v).const_add (19/18:ℝ)).mul_const (Real.log (1/16))).const_add 1)
  convert hL.sub hR using 1
  ring

theorem example_delta_exact :
    detAt exampleMinus (1/2) - detAt (shape (1/4) (1/4)) (1/2) =
    -176465/746496 + (447325/279936)*Real.log 2 + (151759/1679616)*(Real.log 2)^2 := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have ha : (1/16:ℝ) = (2:ℝ)^(-4:ℝ) := by
    rw [Real.rpow_neg h2.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hb : (1/4:ℝ) = (2:ℝ)^(-2:ℝ) := by
    rw [Real.rpow_neg h2.le, Real.rpow_two]
    norm_num
  have hla : Real.log (1/16) = -4*Real.log 2 := by rw [ha, Real.log_rpow h2]
  have hlb : Real.log (1/4) = -2*Real.log 2 := by rw [hb, Real.log_rpow h2]
  have hva : (1/16:ℝ)^(1/2:ℝ) = 1/4 := by
    rw [ha, ← Real.rpow_mul h2.le, show (-4:ℝ)*(1/2) = -2 by norm_num, ← hb]
  have hvb : (1/4:ℝ)^(1/2:ℝ) = 1/2 := by
    rw [hb, ← Real.rpow_mul h2.le, show (-2:ℝ)*(1/2) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hM := exampleMinus_jet (1/2)
  have hP := shape_jet (b:=1/4) (1/4) (1/2) (by norm_num)
  unfold detAt
  rw [hM.2.deriv, hM.1.deriv, hP.2.deriv, hP.1.deriv]
  unfold exampleMinus exampleMinusD shape
  dsimp only
  rw [hla, hlb, hva, hvb]
  ring

/-- The smaller auxiliary remainder gives the larger determinant in this example. -/
theorem example_delta_strict :
    detAt (shape (1/4) (1/4)) (1/2) < detAt exampleMinus (1/2) := by
  apply sub_pos.mp
  rw [example_delta_exact]
  have hl := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hl
  nlinarith only [hl, sq_nonneg (Real.log 2)]


open MeasureTheory

/-- Normalized moment contribution of a linear radius A-Bt on one
interval, using the density 2B(A-Bt) corresponding to its squared survival. -/
def segment (A B x y v : ℝ) : ℝ :=
  v*(v+1)/2 * (∫ t in x..y, 2*A*B*t^(v-1) - 2*B^2*t^v)

theorem segment_eval (A B x y : ℝ) {v : ℝ} (hv : 0 < v) :
    segment A B x y v = A*B*(v+1)*(y^v-x^v)-B^2*v*(y^(v+1)-x^(v+1)) := by
  have hm : -1 < v-1 := by linarith
  have hn : -1 < v := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t^(v-1)) volume x y :=
    intervalIntegral.intervalIntegrable_rpow' hm
  have hj : IntervalIntegrable (fun t : ℝ => t^v) volume x y :=
    intervalIntegral.intervalIntegrable_rpow' hn
  have hv' : 0 < v+1 := by linarith
  rw [segment, intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hm), integral_rpow (Or.inl hn), sub_add_cancel]
  field_simp
  ring

/-- A piecewise linear D(t) = 1-pt-k(t-b)₊, including its atom at height one. -/
def profileP (p k b v : ℝ) : ℝ :=
  segment 1 p 0 b v + segment (1+k*b) (p+k) b 1 v + v*(v+1)/2*(1-p-k*(1-b))^2

theorem profileP_eval (p k b : ℝ) {v : ℝ} (hv : 0 < v) :
    profileP p k b v = p*(v+1)*b^v - p^2*v*b^(v+1) +
      ((1+k*b)*(p+k)*(v+1)*(1-b^v)-(p+k)^2*v*(1-b^(v+1))) +
      v*(v+1)/2*(1-p-k*(1-b))^2 := by
  have hv' : 0 < v+1 := by linarith
  rw [profileP, segment_eval _ _ _ _ hv, segment_eval _ _ _ _ hv,
    Real.zero_rpow hv.ne', Real.zero_rpow hv'.ne', Real.one_rpow, Real.one_rpow]
  ring

theorem shape_integral (p : ℝ) {b v : ℝ} (hb : 0 < b) (ht : b < 1) (hv : 0 < v) :
    profileP p ((1-p)/(1-b)) b v = shape p b v := by
  have h : 1-b ≠ 0 := (sub_pos.mpr ht).ne'
  have hL : 1+(1-p)/(1-b)*b = p+(1-p)/(1-b) := by field_simp; ring
  have hT : 1-p-(1-p)/(1-b)*(1-b) = 0 := by rw [div_mul_cancel₀ _ h, sub_self]
  rw [profileP_eval _ _ b hv, hL, hT, ← shape_closed hb ht]
  ring

theorem minus_integral {v : ℝ} (hv : 0 < v) :
    profileP 0 (8/9) (1/16) v = exampleMinus v := by
  rw [profileP_eval _ _ _ hv, Real.rpow_add_one (by norm_num : (1/16:ℝ) ≠ 0)]
  unfold exampleMinus
  ring

theorem detAt_congr {P Q : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (h : ∀ x : ℝ, 0 < x → P x = Q x) : detAt P q = detAt Q q := by
  have H : P =ᶠ[𝓝 q] Q := by
    filter_upwards [lt_mem_nhds hq] with x hx
    exact h x hx
  unfold detAt
  rw [H.eq_of_nhds, H.deriv_eq, H.deriv.deriv_eq]

theorem example_integral_strict :
    detAt (profileP (1/4) 1 (1/4)) (1/2) < detAt (profileP 0 (8/9) (1/16)) (1/2) := by
  have hp (x : ℝ) (hx : 0 < x) :
      profileP (1/4) 1 (1/4) x = shape (1/4) (1/4) x := by
    convert shape_integral (1/4) (by norm_num : (0:ℝ) < 1/4) (by norm_num) hx using 2
    norm_num
  rw [detAt_congr (by norm_num : (0:ℝ) < 1/2) hp,
    detAt_congr (by norm_num : (0:ℝ) < 1/2) (fun _ hv => minus_integral hv)]
  exact example_delta_strict


/-- Moment integrals for a two-segment profile D(t) = 1-pt-k(t-b)₊.
The auxiliary variable has mass p at zero, density kb/t² on (b,1),
and mass m at one.  The minimum has density twice that density times
1-p-k+kb/t and mass m² at one. -/
def profileRHW (p k b q : ℝ) : ℝ × ℝ × ℝ :=
  let m := 1-p-k*(1-b)
  let i := ∫ t in b..(1:ℝ), t^(q-2)
  let j := ∫ t in b..(1:ℝ), t^(q-1)
  let r := m + k*b*i
  let H := k*b*(i-j)
  let T := m^2 + 2*k*b*((1-p-k)*j + k*b*i)
  (r, H, 2*H+T-r^2)

theorem example_moments :
    profileRHW 0 (8/9) (1/16) (1/2) = (1/2,1/4,1/3) ∧
    profileRHW (1/4) 1 (1/4) (1/2) = (1/2,1/4,3/8) := by
  have a : (1/16:ℝ)^(1/2:ℝ) = 1/4 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have b : (1/4:ℝ)^(1/2:ℝ) = 1/2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have aux {t s : ℝ} (ht : 0 < t) (hs : t^(1/2:ℝ) = s) :
      (∫ x in t..(1:ℝ), x^((1/2:ℝ)-2)) = 2*(s⁻¹-1) ∧
      (∫ x in t..(1:ℝ), x^((1/2:ℝ)-1)) = 2*(1-s) := by
    constructor
    · rw [integral_rpow (Or.inr ⟨by norm_num, Set.not_mem_uIcc_of_lt ht zero_lt_one⟩),
        show (1/2:ℝ)-2+1 = -(1/2) by norm_num,
        Real.one_rpow, Real.rpow_neg ht.le, hs]
      ring
    · rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2-1)),
        sub_add_cancel, Real.one_rpow, hs]
      ring
  have ha := aux (by norm_num) a
  have hb := aux (by norm_num) b
  simp only [profileRHW, ha.1, ha.2, hb.1, hb.2]
  norm_num

end Planar.Delta
