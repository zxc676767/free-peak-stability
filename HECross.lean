import HEDyadic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearMap

noncomputable section
open MeasureTheory Set Filter
open scoped Classical

namespace Planar.HE
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : E →ₗ[ℝ] ℝ} {g f w D : E}
variable {l n a L I y J W R T τ : ℝ} {N : ℕ}

/-- Upper bound for the energy of the clipped component. -/
def energyCap (n a L l : ℝ) (N : ℕ) :=
  1+2*(l/n)^2+4*L^2/(a*n*N)

/-- Only the value of the mixed term between the two components is needed.
In the gradient formula their gradient product vanishes. -/
theorem cross_energy (hsym : ∀ u v, Q u v = Q v u) (hpsd : ∀ u, 0 ≤ Q u u)
    (hs : g=f+w) (hm : M g=0) (he : Q g g ≤ 1)
    (hc : Q f w = M f*M w - I/n) (hw : |M w| ≤ l/n)
    (hi : I ≤ 2*L^2/(a*N)) (hn : 0<n) :
    Q f f ≤ 1+2*(l/n)^2+4*L^2/(a*n*N) := by
  subst g
  rw [map_add] at hm
  simp only [map_add,LinearMap.add_apply,hsym w f,hc,
    show M f= -M w by linarith only [hm]] at he
  have hw' := pow_le_pow_left₀ (abs_nonneg (M w)) hw 2
  rw [sq_abs] at hw'
  have hi' := div_le_div_of_nonneg_right hi hn.le
  rw [← div_mul_eq_div_div,show a * ↑N * n = a * n * ↑N by ring] at hi'
  simp only [div_eq_mul_inv] at hi' he hw' ⊢
  linarith only [he,hw',hi',hpsd w]

/-- Semidefinite Cauchy--Schwarz, including both null cases. -/
theorem cross_cauchy (hsym : ∀ u v, Q u v = Q v u) (hpsd : ∀ u, 0 ≤ Q u u)
    (hf : Q f f ≤ W) (D : E) : |Q f D| ≤ Real.sqrt W * Real.sqrt (Q D D) := by
  have hp (x : ℝ) : 0 ≤ Q f f * (x*x) + (2*Q f D)*x + Q D D := by
    have hx := hpsd (x • f + D)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hsym D f] at hx
    linarith only [hx]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  have hq : (Q f D)^2 ≤ Q f f*Q D D := by linarith only [hd]
  rw [← Real.sqrt_mul ((hpsd f).trans hf),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hq.trans (mul_le_mul_of_nonneg_right hf (hpsd D)))

/-- The test pairing J may be a boundary integral. The estimate remains
valid for any choice of the perturbation scale τ. -/
theorem cross_upper (hsym : ∀ u v, Q u v = Q v u) (hpsd : ∀ u, 0 ≤ Q u u)
    (hf : Q f f ≤ W) (hn : 1≤n) (hy : y ≤ J+2*l)
    (ht : |J+n*(n-1)*Q f D| ≤ 2*R*(n-1)*T*τ) :
    y ≤ n*(n-1)*Real.sqrt W*Real.sqrt (Q D D) + 2*l + 2*R*(n-1)*T*τ := by
  have hc := (neg_le_abs (Q f D)).trans (cross_cauchy hsym hpsd hf D)
  have hp : 0 ≤ n*(n-1) := mul_nonneg (by linarith) (sub_nonneg.mpr hn)
  linarith only [hy,(le_abs_self _).trans ht,mul_le_mul_of_nonneg_left hc hp]


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F H : α → ℝ}

/-- Uniform perturbation cost after a dyadic choice of the clipping threshold.
The estimate also applies when a smaller perturbation scale was chosen. -/
theorem dyadic_scale {i N : ℕ} (hi : i < 2*N)
    (ht : τ ≤ ((2:ℝ)^(3*N))⁻¹) : (2:ℝ)^i * τ ≤ ((2:ℝ)^N)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤2^i)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Combine the choice of dyadic threshold, the clipping energy estimate
and the perturbation test. The ambient vectors may represent boundary
functions on a different coordinate space. -/
theorem dyadic_upper (hsym : ∀ u v, Q u v = Q v u) (hpsd : ∀ u, 0 ≤ Q u u)
    (hm : M g=0) (he : Q g g ≤ 1)
    (hf : Measurable F) (hi : Integrable (fun x => (F x)^2) μ)
    (hh : Measurable H) (ha : 0<a) (hl : ∀ᵐ x ∂μ, a ≤ H x)
    (hL : (∫ x, (F x)^2 ∂μ) ≤ L^2)
    (hN : 1≤N) (hn : 1≤n) (hT : 0≤T) (ht : τ ≤ ((2:ℝ)^(3*N))⁻¹)
    {u w : ℕ → E} {I J : ℕ → ℝ}
    (hdata : ∀ i ∈ Finset.Ico N (2*N),
      g=u i+w i ∧ Q (u i) (w i)=M (u i)*M (w i)-I i/n ∧
      |M (w i)|≤l/n ∧ I i ≤ (∫ x, cost i (H x) (F x) ∂μ) ∧
      y≤J i+2*l ∧ |J i+n*(n-1)*Q (u i) D| ≤ 2*(2:ℝ)^i*(n-1)*T*τ) :
    y ≤ n*(n-1)*Real.sqrt (energyCap n a L l N)*Real.sqrt (Q D D) +
      2*l + 2*(n-1)*T*((2:ℝ)^N)⁻¹ := by
  obtain ⟨i,hit,hcost⟩ := dyadic_clip_ae hf hi hh ha hl hN
  obtain ⟨hs,hc,hw,hI,hy,hJ⟩ := hdata i hit
  have hN' : (0:ℝ) < ↑N := by exact_mod_cast (show 0<N by omega)
  have hI' : I i ≤ 2*L^2/(a*N) :=
    (hI.trans hcost).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity))
  have hE : Q (u i) (u i) ≤ energyCap n a L l N :=
    cross_energy hsym hpsd hs hm he hc hw hI' (by linarith only [hn])
  refine (cross_upper hsym hpsd hE hn hy hJ).trans (add_le_add_left ?_ _)
  have hs' := dyadic_scale (Finset.mem_Ico.mp hit).2 ht
  have hn' : 0 ≤ n-1 := sub_nonneg.mpr hn
  linarith only [mul_le_mul_of_nonneg_left hs' (by positivity : 0≤2*(n-1)*T)]


/-- Symmetric clipping at height 2^i H. -/
def truncate (i : ℕ) (h x : ℝ) := max (-(2:ℝ)^i*h) (min (2^i*h) x)

/-- The discarded tail satisfies a pointwise identity with the mixed mass. -/
theorem truncate_point (i : ℕ) {h : ℝ} (hh : 0<h) (x : ℝ) :
    let u := truncate i h x
    |u| ≤ 2^i*h ∧ u*(x-u)/h = 2^i*|x-u| ∧ 2^i*|x-u| ≤ cost i h x := by
  intro u
  have hp : 0<(2:ℝ)^i*h := by positivity
  unfold u truncate cost
  rw [neg_mul]
  by_cases hi : 2^i*h < x
  · rw [min_eq_left hi.le,max_eq_right (by linarith),abs_of_pos hp,abs_of_pos (hp.trans hi),
      if_pos hi, abs_of_pos (sub_pos.mpr hi)]
    exact ⟨le_rfl,by field_simp;ring, mul_le_mul_of_nonneg_left (sub_le_self x hp.le) (by positivity)⟩
  by_cases hlo : x < -(2^i*h)
  · have hn : x<0 := by linarith
    rw [min_eq_right (not_lt.mp hi),max_eq_left hlo.le,abs_neg,abs_of_pos hp,abs_of_neg hn,
      if_pos (by linarith),abs_of_neg (sub_neg.mpr hlo)]
    exact ⟨le_rfl,by field_simp;ring, mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
  have hx := abs_le.mpr ⟨not_lt.mp hlo,not_lt.mp hi⟩
  rw [min_eq_right (not_lt.mp hi),max_eq_right (not_lt.mp hlo),if_neg (not_lt.mpr hx)]
  simp [hx]


/-- A single clipping threshold controls both the L¹ tail and the mixed
mass. No finite-measure hypothesis is required. -/
theorem truncate_choice (hf : Measurable F) (hi : Integrable (fun x => (F x)^2) μ)
    (hh : Measurable H) (ha : 0<a) (hl : ∀ᵐ x ∂μ, a ≤ H x)
    (hL : (∫ x, (F x)^2 ∂μ) ≤ L^2) (hN : 1≤N) :
    ∃ i ∈ Finset.Ico N (2*N),
      let U := fun x => truncate i (H x) (F x)
      Integrable (fun x => |F x-U x|) μ ∧
      (∫ x, |F x-U x| ∂μ) ≤ 2*L^2/(a*N*2^N) ∧
      (∫ x, U x*(F x-U x)/H x ∂μ) ≤ 2*L^2/(a*N) := by
  obtain ⟨i,hit,hcost⟩ := dyadic_clip_ae hf hi hh ha hl hN
  have hN' : (0:ℝ) < ↑N := by exact_mod_cast (show 0<N by omega)
  have hr : 0 < (2:ℝ)^i := by positivity
  let U := fun x => truncate i (H x) (F x)
  let V := fun x => |F x-U x|
  let C := fun x => cost i (H x) (F x)
  have hC : Integrable C μ := by
    have hv : Integrable (fun x => 2*(F x)^2/a) μ := (hi.const_mul 2).div_const a
    apply hv.mono'
    · have hm : Measurable C := by
        unfold C cost
        have hf' : Measurable (fun x => |F x|) := continuous_abs.measurable.comp hf
        exact Measurable.ite (measurableSet_lt (measurable_const.mul hh) hf')
          (measurable_const.mul hf') measurable_const
      exact hm.aestronglyMeasurable
    refine hl.mono (fun x hx => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg i (H x) (F x))]
    have hu := (cost_progression ha hx (F x) (i+1)).2
    rw [Finset.sum_range_succ] at hu
    exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => cost_nonneg j (H x) (F x)))).trans hu
  have hpt : ∀ᵐ x ∂μ, (2:ℝ)^i*V x ≤ C x :=
    hl.mono (fun x hx => (truncate_point i (ha.trans_le hx) (F x)).2.2)
  have hV : Integrable V μ := by
    have hU : Measurable U := by
      unfold U truncate
      exact (measurable_const.mul hh).max ((measurable_const.mul hh).min hf)
    have hm : Measurable V := continuous_abs.measurable.comp (hf.sub hU)
    apply (hC.div_const ((2:ℝ)^i)).mono' hm.aestronglyMeasurable
    refine hpt.mono (fun x hx => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ V x from abs_nonneg _),le_div_iff₀ hr,mul_comm]
    exact hx
  have hu : (∫ x, (2:ℝ)^i*V x ∂μ) ≤ 2*L^2/(a*N) :=
    ((integral_mono_ae (hV.const_mul _) hC hpt).trans hcost).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity))
  refine ⟨i,hit,hV,?_,?_⟩
  · rw [integral_const_mul] at hu
    have hv : 0 ≤ ∫ x, V x ∂μ := integral_nonneg (fun x => abs_nonneg _)
    rw [div_mul_eq_div_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Finset.mem_Ico.mp hit).1) hv).trans hu
  · exact le_trans (le_of_eq (integral_congr_ae (hl.mono (fun x hx =>
      (truncate_point i (ha.trans_le hx) (F x)).2.1)))) hu


/-- Functional form with the actual symmetric truncation. The representation
hypothesis isolates the gradient identity and the dual mixed-volume test.
The tail and mixed-mass estimates are consequences, not hypotheses. -/
theorem truncate_upper (hsym : ∀ u v, Q u v = Q v u) (hpsd : ∀ u, 0 ≤ Q u u)
    (hm : M g=0) (he : Q g g ≤ 1)
    (hf : Measurable F) (hi : Integrable (fun x => (F x)^2) μ)
    (hh : Measurable H) (ha : 0<a) (hl : ∀ᵐ x ∂μ, a ≤ H x)
    (hL : (∫ x, (F x)^2 ∂μ) ≤ L^2)
    (hN : 1≤N) (hn : 1≤n) (hT : 0≤T) (ht : τ ≤ ((2:ℝ)^(3*N))⁻¹)
    (htest : ∀ i ∈ Finset.Ico N (2*N),
      let U := fun x => truncate i (H x) (F x)
      let m := ∫ x, |F x-U x| ∂μ
      ∃ (u w : E) (J : ℝ),
        g=u+w ∧ Q u w=M u*M w-(∫ x, U x*(F x-U x)/H x ∂μ)/n ∧
        |M w|≤m/n ∧ y≤J+2*m ∧ |J+n*(n-1)*Q u D| ≤ 2*(2:ℝ)^i*(n-1)*T*τ) :
    let l := 2*L^2/(a*N*2^N)
    y ≤ n*(n-1)*Real.sqrt (energyCap n a L l N)*Real.sqrt (Q D D) +
      2*l + 2*(n-1)*T*((2:ℝ)^N)⁻¹ := by
  intro l
  obtain ⟨i,hit,_,hw,hI⟩ := truncate_choice hf hi hh ha hl hL hN
  obtain ⟨u,w,J,hs,hc,hM,hy,hJ⟩ := htest i hit
  have hn' : 0<n := by linarith only [hn]
  have hM' : |M w| ≤ l/n := hM.trans (div_le_div_of_nonneg_right hw hn'.le)
  have hy' : y≤J+2*l := hy.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hw (by norm_num)) J)
  have hE : Q u u ≤ energyCap n a L l N :=
    cross_energy hsym hpsd hs hm he hc hM' hI hn'
  refine (cross_upper hsym hpsd hE hn hy' hJ).trans (add_le_add_left ?_ _)
  have hs' := dyadic_scale (Finset.mem_Ico.mp hit).2 ht
  have hn'' : 0 ≤ n-1 := sub_nonneg.mpr hn
  linarith only [mul_le_mul_of_nonneg_left hs' (by positivity : 0≤2*(n-1)*T)]

end Planar.HE
