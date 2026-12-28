import LDPolar

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LD
open KY
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ
local notation "R₊" => Ioi (0 : ℝ)
local notation "S" => sphere (0:E) 1

/-- Indicator of a set with values zero and one. -/
def bit {α : Type*} (A : Set α) := A.indicator (fun _ => (1:ℝ))

theorem bit_int {α : Type*} [MeasurableSpace α] {ν : Measure α} {A : Set α}
    (ha : MeasurableSet A) (hf : ν A < ∞) : Integrable (bit A) ν :=
  (integrable_indicator_iff ha).mpr (integrableOn_const.mpr (Or.inr hf))

theorem bit_mass {α : Type*} [MeasurableSpace α] {ν : Measure α} {A : Set α}
    (ha : MeasurableSet A) : (∫ x, bit A x ∂ν) = ν.real A := by
  rw [bit,integral_indicator_const _ ha,smul_eq_mul,mul_one]

theorem nested {α : Type*} [MeasurableSpace α] {ν : Measure α} {A B : Set α}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hf : ν A < ∞) (hg : ν B < ∞) (h : B ⊆ A) :
    (∫ x, |bit A x-bit B x| ∂ν) = |ν.real A-ν.real B| := by
  have hp (x : α) : 0 ≤ bit A x-bit B x := by
    by_cases hx : x ∈ B
    · simp [bit,hx,h hx]
    by_cases hy : x ∈ A <;> simp [bit,hx,hy]
  simp_rw [abs_of_nonneg (hp _)]
  rw [integral_sub (bit_int ha hf) (bit_int hb hg),bit_mass ha,bit_mass hb,
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono h hf.ne))]

def primitive (n : ℕ) (t : ℝ) := t^n/(n:ℝ)

theorem radial_mass (n : ℕ) (hn : 0<n) (u : R₊) :
    (Measure.volumeIoiPow (n-1)).real (Iio u) = primitive n u.1 := by
  have h := u.2.out
  rw [Measure.real,Measure.volumeIoiPow_apply_Iio,Nat.sub_add_cancel hn,
    Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem radial_cost (n : ℕ) (hn : 0<n) (u v : R₊) :
    (∫ r, |bit (Iio u) r-bit (Iio v) r| ∂Measure.volumeIoiPow (n-1)) =
      |primitive n u.1 - primitive n v.1| := by
  have hf (w : R₊) : Measure.volumeIoiPow (n-1) (Iio w) < ∞ := by
    rw [Measure.volumeIoiPow_apply_Iio];exact ENNReal.ofReal_lt_top
  rw [← radial_mass n hn u,← radial_mass n hn v]
  rcases le_total v u with h|h
  · exact nested measurableSet_Iio measurableSet_Iio (hf u) (hf v) (Iio_subset_Iio h)
  simp_rw [abs_sub_comm (bit (Iio u) _) (bit (Iio v) _)]
  rw [abs_sub_comm ((Measure.volumeIoiPow (n-1)).real _)]
  exact nested measurableSet_Iio measurableSet_Iio (hf v) (hf u) (Iio_subset_Iio h)

omit [Nontrivial E] in
theorem bit_interior_ae (K : Profile μ) :
    bit K.body =ᵐ[μ] bit (interior K.body) := by
  have h : ∀ᵐ x ∂μ, x ∉ frontier K.body := by
    rw [ae_iff]
    simpa using K.hc.addHaar_frontier μ
  filter_upwards [h] with x hx
  by_cases hi : x ∈ interior K.body
  · simp [bit,hi,interior_subset hi]
  have hk : x ∉ K.body := fun h => hx ⟨subset_closure h,hi⟩
  simp [bit,hi,hk]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem bit_interior_int (K : Profile μ) : Integrable (bit (interior K.body)) μ :=
  bit_int isOpen_interior.measurableSet
    ((measure_mono interior_subset).trans_lt K.hk.measure_lt_top)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem bit_section (K : Profile μ) :
    ∀ᵐ ω ∂μ.toSphere, ∃ h : 0 < K.r ω, ∀ r : R₊,
      bit (interior K.body) (r.1 • ω.1) = bit (Iio (⟨K.r ω,h⟩ : R₊)) r := by
  filter_upwards [gauge_ray K] with ω h
  refine ⟨h.1, fun r => ?_⟩
  by_cases hr : r.1 < K.r ω
  · have hr' : r ∈ Iio (⟨K.r ω,h.1⟩ : R₊) := hr
    simp [bit,(h.2 r).mpr hr,hr']
  have hr' : r ∉ Iio (⟨K.r ω,h.1⟩ : R₊) := hr
  simp [bit,mt (h.2 r).mp hr,hr']

theorem mass (K : Profile μ) :
    μ.real K.body = ∫ ω, primitive (dim E) (K.r ω) ∂μ.toSphere := by
  rw [← bit_mass K.hk.measurableSet,integral_congr_ae (bit_interior_ae K),
    polar_integral (bit_interior_int K)]
  apply integral_congr_ae
  filter_upwards [bit_section K] with ω h
  obtain ⟨hp,he⟩ := h
  simp_rw [he]
  rw [bit_mass measurableSet_Iio, radial_mass _ Module.finrank_pos]

def cost (μ : Measure E) (K G : Set E) :=
  ∫ x, |bit K x-bit G x| ∂μ

/-- Exact angular cost formula; no differentiability of the bodies. -/
theorem cost_eq (G K : Profile μ) :
    cost μ G.body K.body = ∫ ω,
      |primitive (dim E) (G.r ω)-primitive (dim E) (K.r ω)| ∂μ.toSphere := by
  unfold cost
  have h : (fun x => |bit G.body x-bit K.body x|) =ᵐ[μ]
      (fun x => |bit (interior G.body) x-bit (interior K.body) x|) := by
    filter_upwards [bit_interior_ae G,bit_interior_ae K] with x hx hy
    rw [hx,hy]
  have hi : Integrable (fun x => |bit (interior G.body) x-bit (interior K.body) x|) μ :=
    ((bit_interior_int G).sub (bit_interior_int K)).abs
  rw [integral_congr_ae h,polar_integral hi]
  apply integral_congr_ae
  filter_upwards [bit_section G,bit_section K] with ω hg hk
  obtain ⟨hp,he⟩ := hg
  obtain ⟨hp',he'⟩ := hk
  simp only [Pi.sub_apply,he,he']
  exact radial_cost _ Module.finrank_pos _ _

end Planar.LD

