import Z7PBase
import JANat

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7P
open QP
variable {m k i : ℕ} {c γ d a u v D : ℝ}


def gam (c : ℝ) := (1-c^2)/2
def rad (D : ℝ) (m : ℕ) := 1/(D*Real.sqrt m)
def covL (c d : ℝ) := ∫ e, (e-1)*(L c d e-M c d) ∂CX.noise
def varL (c d : ℝ) := ∫ e, (L c d e-M c d)^2 ∂CX.noise
def wt (c γ d : ℝ) (m i : ℕ) :=
  if i < m then c^2-2*c*γ*covL c d-(2*(i:ℝ)+1)*γ^2*varL c d else c^2
def latV (c γ d : ℝ) (k : ℕ) :=
  c^2 + 2*k*c*γ*covL c d + (k:ℝ)^2*γ^2*varL c d
def latA (c γ d : ℝ) (k : ℕ) := ∫ e, (lat c γ d k e)^3 ∂CX.noise

theorem budget_eq (c γ d : ℝ) (hk : k ≤ m) :
    budget (wt c γ d m) k = k*c^2 - 2*k*c*γ*covL c d - (k:ℝ)^2*γ^2*varL c d := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    rw [budget,Finset.sum_range_succ,← budget,ih (by omega),wt,if_pos (show k<m by omega)]
    push_cast
    ring

theorem variance_eq (c γ d : ℝ) (hk : k ≤ m) :
    latV c γ d k + budget (wt c γ d m) k = c^2*((k:ℝ)+1) := by
  rw [budget_eq _ _ _ hk,latV];ring

theorem L_mem (hc : c < 1) (hd : 0 ≤ d) {e : ℝ} (he : 0 ≤ e) :
    L c d e ∈ Icc 0 d := by
  have hx := first_mem hc he
  have hp := scale_pos hd hx.1
  have hs : 1 ≤ scale d (first c e) :=
    le_add_of_nonneg_right (mul_nonneg hd hx.1)
  refine ⟨Real.log_nonneg hs,(Real.log_le_sub_one_of_pos hp).trans ?_⟩
  rw [scale,add_sub_cancel_left]
  exact mul_le_of_le_one_right hd hx.2.le

theorem L_int (hc : c < 1) (hd : 0 ≤ d) :
    Integrable (L c d) CX.noise := by
  apply (integrable_const d).mono' (L_meas _ _).aestronglyMeasurable
  filter_upwards [CX.noise_nonneg] with e he
  have hm := L_mem hc hd he
  rw [Real.norm_eq_abs,abs_of_nonneg hm.1];exact hm.2

theorem M_mem (hc : c < 1) (hd : 0 ≤ d) : M c d ∈ Icc 0 d := by
  have h : ∀ᵐ e ∂CX.noise, L c d e ∈ Icc 0 d :=
    CX.noise_nonneg.mono fun _ he => L_mem hc hd he
  refine ⟨integral_nonneg_of_ae (h.mono fun _ he => he.1),?_⟩
  have ht := integral_mono_ae (L_int hc hd) (integrable_const d) (h.mono fun _ he => he.2)
  simpa [M] using ht

theorem centered_bound (hc : c < 1) (hd : 0 ≤ d) {e : ℝ} (he : 0 ≤ e) :
    |L c d e - M c d| ≤ d := by
  obtain ⟨hl,hu⟩ := L_mem hc hd he
  obtain ⟨hl',hu'⟩ := M_mem hc hd
  rw [abs_le]
  constructor <;> linarith

theorem varL_int (hc : c < 1) (hd : 0 ≤ d) :
    Integrable (fun e => (L c d e - M c d)^2) CX.noise := by
  apply (integrable_const (d^2)).mono'
    (((L_meas c d).sub measurable_const).pow_const _).aestronglyMeasurable
  filter_upwards [CX.noise_nonneg] with e he
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (centered_bound hc hd he) 2

theorem varL_bounds (hc : c < 1) (hd : 0 ≤ d) : varL c d ∈ Icc 0 (d^2) := by
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  have h : ∀ᵐ e ∂CX.noise, (L c d e - M c d)^2 ≤ d^2 := by
    filter_upwards [CX.noise_nonneg] with e he
    simpa using pow_le_pow_left₀ (abs_nonneg _) (centered_bound hc hd he) 2
  simpa [varL] using integral_mono_ae (varL_int hc hd) (integrable_const (d^2)) h

theorem covL_major (hc : c < 1) (hd : 0 ≤ d) :
    ∀ᵐ e ∂CX.noise, |(e-1)*(L c d e - M c d)| ≤ (e+1)*d := by
  filter_upwards [CX.noise_nonneg] with e he
  have h : |e-1| ≤ e+1 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  exact mul_le_mul h (centered_bound hc hd he) (abs_nonneg _) (by positivity)

theorem covL_int (hc : c < 1) (hd : 0 ≤ d) :
    Integrable (fun e => (e-1)*(L c d e - M c d)) CX.noise := by
  apply ((CX.noise_first.add (integrable_const (1:ℝ))).mul_const d).mono'
    ((measurable_id'.sub measurable_const).mul ((L_meas c d).sub measurable_const)).aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using covL_major hc hd

theorem covL_bounds (hc : c < 1) (hd : 0 ≤ d) : |covL c d| ≤ 2*d := by
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono_ae (covL_int hc hd).abs
    ((CX.noise_first.add (integrable_const (1:ℝ))).mul_const d) (covL_major hc hd)
  simp only [Pi.add_apply] at h
  erw [integral_mul_const,integral_add CX.noise_first (integrable_const _),
    CX.noise_mean,integral_const,measureReal_univ_eq_one,one_smul] at h
  linarith only [h]

end Planar.Z7P
