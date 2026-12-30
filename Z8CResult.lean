import Z8CDistance
import Z8BNumeric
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

theorem Limit.exceeds (H : Limit p a) (ha : 0 < a) (hc : C < Z8B.score a) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ Law 0 (p n) ∧ 0 < BL.variance (p n) ∧
      C * cost (p n) < QC.kol (p n) := by
  have ht : Continuous (test a) :=
    (by fun_prop : Continuous (fun y => Real.exp (a*(y-1)))).sub
      (QS.Phi_cont.comp (by fun_prop : Continuous (fun y => (y-M a)/Real.sqrt (V a))))
  rw [← test_zero ha] at hc
  have e : ∀ᶠ y in 𝓝[>] (0:ℝ), C < test a y :=
    (ht.continuousWithinAt).eventually (lt_mem_nhds hc)
  obtain ⟨y,hy,hc'⟩ := (Eventually.and (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)) e).exists
  have hl := (H.lim y hy).sub (QS.Phi_cont.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=y) |>.sub (H.mean ha)).div
      (H.variance ha).sqrt (Real.sqrt_pos.mpr (Vpos ha)).ne'))
  have hr := (H.cost_one ha).const_mul C
  rw [mul_one] at hr
  obtain ⟨b,hb,hb'⟩ := exists_between hc'
  filter_upwards [eventually_gt_atTop 0,H.positive ha,
    hr.eventually_lt_const hb,hl.eventually (lt_mem_nhds hb')] with n hn hv h₁ h₂
  exact ⟨hn,H.law n hn,hv,(lt_trans h₁ h₂).trans_le (lower_at hn (H.law n hn) hv y)⟩

def Acceptable (C : ℝ) := ∀ n : ℕ, 0 < n → ∀ f : Space n → ℝ, Law 0 f →
  0 < BL.variance f → QC.kol f ≤ C * cost f
def best : ℝ := sInf {C : ℝ | Acceptable C}

theorem cost_pos (hn : 0 < n) (hf : Law 0 f) : 0 < cost f := by
  have hle : BL.variance f ≤ (n:ℝ) := (QS.raw hn hf (by norm_num : (0:ℝ) < 1) 0).1
  exact add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr
    ((div_le_one (by positivity : 0 < (n:ℝ))).mpr hle))

theorem admissible : Acceptable Z7.universal := fun _ hn _ hf hv => Z7.linear hn hf hv

theorem best_ge (ha : 0 < a) : Z8B.score a ≤ best := by
  apply le_csInf (show {C : ℝ | Acceptable C}.Nonempty from ⟨_,admissible⟩)
  intro C hC
  by_contra! h
  obtain ⟨p,H⟩ := exists_limit ha
  obtain ⟨n, hn, hp, hv, he⟩ := (H.exceeds ha h).exists
  exact not_le.mpr he (hC n hn _ hp hv)

theorem certificate : 0.53039086412 < best :=
  Z8B.score_lower.trans_le (best_ge (by norm_num))

end Planar.Z8C