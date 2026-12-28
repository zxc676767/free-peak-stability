import Shared

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Planar

abbrev unitM : Measure ℝ := volume.restrict (Ioo 0 1)

structure Nice (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ M : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, |f t| ≤ M

variable {q x : ℝ} {f g : ℝ → ℝ}

theorem nice_one : Nice (fun _ => 1) :=
  ⟨measurable_const, 1, fun _ _ => le_of_eq (abs_one)⟩

theorem nice_mem (hm : Measurable f) (h : ∀ t ∈ Ioo (0:ℝ) 1, f t ∈ Icc (0:ℝ) 1) :
    Nice f := by
  refine ⟨hm, 1, fun t ht => ?_⟩
  rw [abs_of_nonneg (h t ht).1]
  exact (h t ht).2

theorem hinge_mem (hx : 0 ≤ x) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    hinge x t ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg hx ht.1.le)) zero_le_one⟩

theorem nice_hinge (hx : 0 ≤ x) : Nice (hinge x) := by
  apply nice_mem _ (hinge_mem hx)
  unfold hinge
  fun_prop

theorem Nice.sub (hf : Nice f) (hg : Nice g) : Nice (fun t => f t - g t) := by
  obtain ⟨a, ha⟩ := hf.bdd
  obtain ⟨b, hb⟩ := hg.bdd
  exact ⟨hf.meas.sub hg.meas, a+b, fun t ht =>
    (abs_sub _ _).trans (add_le_add (ha t ht) (hb t ht))⟩

theorem Nice.mul (hf : Nice f) (hg : Nice g) : Nice (fun t => f t * g t) := by
  obtain ⟨a, ha⟩ := hf.bdd
  obtain ⟨b, hb⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, a*b, fun t ht => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha t ht) (hb t ht) (abs_nonneg _) ((abs_nonneg _).trans (ha t ht))

theorem nice_const (c : ℝ) : Nice (fun _ => c) :=
  ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

theorem Nice.sq (hf : Nice f) : Nice (fun t => f t ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem Nice.intPow (hf : Nice f) {s : ℝ} (hs : -1 < s) (c : ℝ) :
    Integrable (fun t => (c*t^s)*f t) unitM := by
  obtain ⟨a, ha⟩ := hf.bdd
  have hi : Integrable (fun t : ℝ => t ^ s) unitM :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ) < 1 by norm_num)).mpr hs
  apply (hi.const_mul (|c| * a)).mono'
  · have hm := hf.meas
    exact (by fun_prop : Measurable (fun t : ℝ => c * t^s * f t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hn := Real.rpow_nonneg ht.1.le s
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    calc
      _ ≤ |c| * t ^ s * a := mul_le_mul_of_nonneg_left (ha t ht) (mul_nonneg (abs_nonneg _) hn)
      _ = _ := by ring

theorem Nice.ip (hf : Nice f) (hq : 0 < q) :
    Integrable (fun t : ℝ => ((q+1)*t^q)*f t) unitM :=
  hf.intPow (by linarith) _

theorem Nice.ir (hf : Nice f) (hq : 0 < q) :
    Integrable (fun t : ℝ => (q*t^(q-1))*f t) unitM :=
  hf.intPow (by linarith) _

theorem pi_sub (hq : 0 < q) (hf : Nice f) (hg : Nice g) :
    piM q (fun t => f t - g t) = piM q f - piM q g := by
  simp only [piM, mul_sub]
  exact integral_sub (hf.ip hq) (hg.ip hq)

theorem pi_mul (q c : ℝ) (f : ℝ → ℝ) :
    piM q (fun t => c * f t) = c * piM q f := by
  unfold piM
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem rho_mul (q c : ℝ) (f : ℝ → ℝ) :
    rho q (fun t => c * f t) = c * rho q f := by
  unfold rho
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem pi_zero_iff (hq : 0 < q) (hf : Nice f) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f t) :
    0 ≤ piM q f ∧ (piM q f = 0 ↔ ∀ᵐ t ∂unitM, f t = 0) := by
  have ht : ∀ᵐ t ∂unitM, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have pos : 0 ≤ᵐ[unitM] (fun t : ℝ => ((q+1)*t^q)*f t) := by
    filter_upwards [ht] with t h
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h.1.le _)) (hp t h)
  refine ⟨integral_nonneg_of_ae pos, ?_⟩
  unfold piM
  rw [integral_eq_zero_iff_of_nonneg_ae pos (hf.ip hq)]
  constructor
  · intro he
    filter_upwards [he,ht] with t e th
    have h : 0 < t := th.1
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · intro he
    filter_upwards [he] with t e
    simp [e]

end Planar
