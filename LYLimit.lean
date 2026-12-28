import LYSqueeze
noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical
namespace Planar.LY
open KY LD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "S" => sphere (0:E) 1
local notation "D" => E →L[ℝ] ℝ
variable {K : LD.Profile μ} {G H : ℕ → LD.Profile μ}
  {ω : sphere (0:E) 1} {z : E →L[ℝ] ℝ} {A : ℝ} {δ : ℕ → ℝ}
  {b : ℕ → (E →L[ℝ] ℝ) → E → ℝ}


def TraceLimit (K : LD.Profile μ) (b : ℕ → (E →L[ℝ] ℝ) → E → ℝ)
    (w : sphere (0:E) 1 → ℝ) := ∀ᵐ ω ∂μ.toSphere,
  ∀ (p : ℕ → E →L[ℝ] ℝ) (x : ℕ → E),
  Tendsto p atTop (𝓝 (normal K ω)) → Tendsto x atTop (𝓝 (K.r ω • ω.1)) →
    Tendsto (fun j => b j (p j) (x j)) atTop (𝓝 (w ω))

def diff (G H : ℕ → LD.Profile μ) (δ : ℕ → ℝ) (j : ℕ) (ω : sphere (0:E) 1) :=
  ((H j).r ω-(G j).r ω)/δ j


variable {w : sphere (0:E) 1 → ℝ}

theorem pointwise (hG : closeTo K G)
    (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, Perturb (G j) (H j) A (δ j) (b j))
    (hw : TraceLimit K b w) :
    ∀ᵐ ω ∂μ.toSphere, Tendsto (fun j => diff G H δ j ω) atTop (𝓝 (K.r ω*w ω)) := by
  filter_upwards [normal_ae K,close_radial hG,hw,ae_all_iff.mpr (fun j => (G j).ray),
    ae_all_iff.mpr (fun j => (H j).ray)] with ω hz hr hw' hg hh
  choose p hp using fun j => contact_exists _ (hg j)
  choose q hq he using fun j => (h j).active _ (hh j).2.1 (hh j).2.2
  have hp' := contact_tendsto hG hr hp hz.2
  have hu : Tendsto (fun j => (H j).r ω-(G j).r ω) atTop (𝓝 0) := by
    have hl := (hr.mul_const A).mul ht
    rw [mul_zero] at hl
    refine squeeze_zero_norm (fun j => ?_) hl
    rw [Real.norm_eq_abs]
    have he' := bounded (h j) (hd j) (hg j) (hh j)
    rwa [abs_div,abs_of_pos (hd j),div_le_iff₀ (hd j)] at he'
  have hv : Tendsto (fun j => (H j).r ω) atTop (𝓝 (K.r ω)) := by
    simpa using hu.add hr
  have ha : Tendsto (fun j => δ j*b j (q j) ((H j).r ω • ω.1)) atTop (𝓝 0) := by
    have hl := ht.mul_const A
    rw [zero_mul] at hl
    refine squeeze_zero_norm (fun j => ?_) hl
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd j)]
    exact mul_le_mul_of_nonneg_left ((h j).bound _ (hh j).2.1 _ (hq j)) (hd j).le
  have hb := ha.const_add 1
  rw [add_zero] at hb
  have hq' := approx_limit (G:=G) (H:=H) hG hv hq (hb.congr
    (fun j => by rw [← he j,map_smul,smul_eq_mul])) hz.2
  have hy := hv.smul_const ω.1
  have ht' (j) := slopes (h j) (hd j) ⟨(hg j).1,(hg j).2.1⟩ ⟨(hh j).1,(hh j).2.1⟩
    (hp j) (hq j) (he j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hr.mul (hw' q _ hq' hy))
    (hr.mul (hw' p _ hp' hy)) (fun j => (ht' j).1) (fun j => (ht' j).2)

end Planar.LY
