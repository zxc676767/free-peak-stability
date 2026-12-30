import QSThreshold
import Z8CMoments
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Classical
namespace Planar.Z8C
open ND Dimension
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → ℝ} {n : ℕ} {f : Space n → ℝ} {a t C : ℝ}

local notation "J" => Ioc (0:ℝ) 1

variable {p : ∀ n, Space n → ℝ}

def cost (f : Space n → ℝ) := 1/Real.sqrt n + (1-BL.variance f/n)
def test (a y : ℝ) := Real.exp (a*(y-1))-QC.Phi ((y-M a)/Real.sqrt (V a))

theorem test_zero (ha : 0 < a) : test a 0 = Z8B.score a := by
  have h : 0 < 1-2*a*Real.exp (-a)-Real.exp (-a)^2 := by
    have := Vpos ha
    rwa [V,lt_div_iff₀ (sq_pos_of_pos ha),zero_mul] at this
  simp only [test,Z8B.score,V,M,zero_sub,mul_neg_one,
    Real.sqrt_div h.le,Real.sqrt_sq ha.le]
  congr 2
  field_simp

theorem lower_at (hn : 0 < n) (hf : Law 0 f) (hv : 0 < BL.variance f) (y : ℝ) :
    (sampling f).real {x | (n:ℝ)*information f x ≤ y} -
      QC.Phi ((y-(n:ℝ)*BL.mean f)/Real.sqrt ((n:ℝ)^2*BL.variance f)) ≤ QC.kol f := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hv
  let t := (y-(n:ℝ)*BL.mean f)/Real.sqrt ((n:ℝ)^2*BL.variance f)
  have he : {x | (n:ℝ)*information f x ≤ y} = {x | QC.standardized f x ≤ t} := by
    ext x
    simp only [mem_setOf,QC.standardized,t,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    rw [div_le_div_iff₀ hs (mul_pos hp hs)]
    calc
      _ ↔ (n:ℝ)*(information f x-BL.mean f) ≤ y-n*BL.mean f := by rw [mul_sub,sub_le_sub_iff_right]
      _ ↔ _ := by
                   rw [show (information f x-BL.mean f)*((n:ℝ)*Real.sqrt (BL.variance f)) =
                        ((n:ℝ)*(information f x-BL.mean f))*Real.sqrt (BL.variance f) by ring,
                       mul_le_mul_iff_of_pos_right hs]
  rw [he]
  exact (le_abs_self _).trans (QC.kol_ge hf t)

theorem Limit.positive (H : Limit p a) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < BL.variance (p n) := by
  filter_upwards [(H.variance ha).eventually (lt_mem_nhds (Vpos ha))] with n hn
  exact pos_of_mul_pos_right hn (sq_nonneg _)

theorem Limit.small (H : Limit p a) (ha : 0 < a) :
    Tendsto (fun n => BL.variance (p n)) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he := (H.variance ha).div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hn)
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^2 ≠ 0)

theorem Limit.cost_one (H : Limit p a) (ha : 0 < a) :
    Tendsto (fun n => cost (p n)) atTop (𝓝 1) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := ((QS.sqrt_top.comp hn).const_div_atTop 1).add
    (tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((H.small ha).div_atTop hn))
  simpa [cost,Function.comp_def] using h

end Planar.Z8C