import BPDominance

/-! Independent tail and polynomial moment estimates for both Y and Z of any admissible Euclidean law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Planar.BP
open Ref CX

variable {n k : ℕ} {s a b c d x y u v m : ℝ} {F G : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem arc_exponential (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : Arc s F) (ht : ∀ t > 0, tilt μ X t = (F t)^n)
    (hx : Measurable X) (hu : 0 ≤ u) (hu' : u < min 1 (1+(n:ℝ)*s)) :
    Integrable (fun x => Real.exp (u*X x)) μ ∧
    Integrable (fun z => Real.exp (u*Z X z)) (μ.prod noise) := by
  have hE : Measurable (fun y : ℝ => Real.exp (u*y)) := by fun_prop
  have hi := (weighted_iff hx hE).mp (arc_exp hn hs h ht hx hu hu')
  refine ⟨?_,hi⟩
  have hj : Integrable (fun z : Ω × ℝ => Real.exp (u*X z.1)) (μ.prod noise) := by
    refine hi.mono' (hE.comp (hx.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae noise_nonneg] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) hu)
  simpa using hj.integral_prod_left

theorem arc_poly (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : Arc s F) (ht : ∀ t > 0, tilt μ X t = (F t)^n)
    (hx : Measurable X) (hnn : ∀ᵐ x ∂μ, 0 ≤ X x) (k : ℕ) :
    Integrable (fun x => X x ^ k) μ ∧
    Integrable (fun z => Z X z ^ k) (μ.prod noise) ∧
    Integrable (fun y => p μ X y * y^k) := by
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min zero_lt_one hs)
  obtain ⟨hi,hj⟩ := arc_exponential hn hs h ht hx hu.le hu'
  have hZ : Measurable (Z X) := (hx.comp measurable_fst).add measurable_snd
  have hi' := pow_integrable hZ (Z_nn hnn) hu hj k
  exact ⟨pow_integrable hx hnn hu hi k,hi',
    (weighted_iff hx (show Measurable (fun t : ℝ => t^k) by fun_prop)).mpr hi'⟩

open ND Dimension
variable {f : Space n → ℝ}

theorem law_exponential (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (hu : 0 ≤ u) (hu' : u < min 1 (1+(n:ℝ)*s)) :
    Integrable (fun x => Real.exp (u*information f x)) (sampling f) ∧
    Integrable (fun z => Real.exp (u*Z (information f) z)) ((sampling f).prod noise) := by
  letI := hf.sampling_prob
  obtain ⟨F,h,ht⟩ := info_arc hf hn
  exact arc_exponential hn hs h ht (info_meas hf) hu hu'

theorem law_poly (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) (k : ℕ) :
    Integrable (fun x => information f x ^ k) (sampling f) ∧
    Integrable (fun z => Z (information f) z ^ k) ((sampling f).prod noise) ∧
    Integrable (fun y => p (sampling f) (information f) y * y^k) := by
  letI := hf.sampling_prob
  obtain ⟨F,h,ht⟩ := info_arc hf hn
  exact arc_poly hn hs h ht (info_meas hf) (info_nn hf) k

theorem law_ratio (hf : Law s f) (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s) :
    AntitoneOn (fun t => p (sampling f) (information f) t /
      p (Center.cube n) (Center.W n s) t) (Ioi (0:ℝ)) := by
  obtain ⟨F,h,ht⟩ := info_arc hf hn
  exact ratio_antitone hs h ht

end Planar.BP

